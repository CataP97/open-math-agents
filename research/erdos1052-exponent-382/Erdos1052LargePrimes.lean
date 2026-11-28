import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-! A partial-factorization primality certificate for the repeated-11 branch. -/

namespace Erdos1052Pocklington

private theorem full_multiplicity_of_order {m o q : ℕ} (hm : m ≠ 0) (hq : q.Prime)
    (hD : o ∣ m) (hO : ¬ o ∣ m/q) :
    m.factorization q = o.factorization q := by
  obtain ⟨t, rfl⟩ := hD
  have ho : o ≠ 0 := fun hz => hm (by rw [hz, zero_mul])
  have ht : t ≠ 0 := fun hz => hm (by rw [hz, mul_zero])
  rw [Nat.factorization_mul ho ht, Finsupp.coe_add, Pi.add_apply]
  have hNo : ¬ q ∣ t := by
    intro hqt
    obtain ⟨v, hv⟩ := hqt
    apply hO
    refine ⟨v, ?_⟩
    rw [hv, Nat.mul_left_comm o q]
    exact Nat.mul_div_cancel_left _ hq.pos
  rw [Nat.factorization_eq_zero_of_not_dvd hNo, add_zero]

/-- Pocklington's criterion. Only a divisor of n-1 greater than the square
root is needed. Each witnessing power minus one is a unit modulo n. -/
theorem prime_of_large_factor {n F : ℕ} (hn : 2 ≤ n) (hF : F ∣ n-1)
    (hBig : n < F^2)
    (hCert : ∀ q, q.Prime → q ∣ F → ∃ a : ZMod n,
      a^(n-1) = 1 ∧ IsUnit (a^((n-1)/q)-1)) :
    n.Prime := by
  by_contra hComposite
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  let _ : Fact p.Prime := ⟨hp⟩
  let f : ZMod n →+* ZMod p := ZMod.castHom (Nat.minFac_dvd n) (ZMod p)
  have hSq : p^2 ≤ n := Nat.minFac_sq_le_self (by omega) hComposite
  have hm : n-1 ≠ 0 := by omega
  have hp0 : p-1 ≠ 0 := by have := hp.two_le; omega
  have hF0 : F ≠ 0 := fun hz => hm (by simpa [hz] using hF)
  have hFV := (Nat.factorization_le_iff_dvd hF0 hm).mpr hF
  have hFD : F ∣ p-1 := by
    apply (Nat.factorization_le_iff_dvd hF0 hp0).mp
    intro q
    by_cases hz : F.factorization q = 0
    · omega
    have hq : q.Prime := by
      by_contra hNot
      exact hz (Nat.factorization_eq_zero_of_not_prime _ hNot)
    obtain ⟨a, hOne, hUnit⟩ := hCert q hq (Nat.dvd_of_factorization_pos hz)
    have hOne' : (f a)^(n-1) = 1 := by simpa only [map_pow, map_one] using congrArg f hOne
    have hNe : f a ≠ 0 := by
      intro hZero
      rw [hZero, zero_pow hm] at hOne'
      exact zero_ne_one hOne'
    have hNotOne : (f a)^((n-1)/q) ≠ 1 := by
      intro he
      apply (hUnit.map f).ne_zero
      simp only [map_sub, map_pow, map_one, he, sub_self]
    let o := orderOf (f a)
    have hoD : o ∣ n-1 := orderOf_dvd_iff_pow_eq_one.mpr hOne'
    have hoN : ¬ o ∣ (n-1)/q := fun hd =>
      hNotOne (orderOf_dvd_iff_pow_eq_one.mp hd)
    have hoP : o ∣ p-1 := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hNe)
    have hoNZ : o ≠ 0 := fun hZero => hm (by simpa [hZero] using hoD)
    have hEq := full_multiplicity_of_order hm hq hoD hoN
    have hPV := (Nat.factorization_le_iff_dvd hoNZ hp0).mpr hoP
    change F.factorization q ≤ (p-1).factorization q
    exact (hFV q).trans (hEq ▸ hPV q)
  have hSize := (Nat.le_of_dvd (Nat.pos_of_ne_zero hp0) hFD).trans (Nat.sub_le p 1)
  exact (Nat.not_lt_of_ge ((Nat.pow_le_pow_left hSize 2).trans hSq)) hBig

/-- List form of a partial certificate, with one base for all certified factors. -/
theorem prime_from_partial_factor_list {n : ℕ} (a : ZMod n) (fac : List (ℕ × ℕ))
    (hn : 2 ≤ n)
    (hD : (fac.map (fun q => q.1 ^ q.2)).prod ∣ n-1)
    (hSquare : n < ((fac.map (fun q => q.1 ^ q.2)).prod)^2)
    (hPrime : ∀ q ∈ fac, q.1.Prime)
    (hOne : a^(n-1) = 1)
    (hUnit : ∀ q ∈ fac, IsUnit (a^((n-1)/q.1)-1)) : n.Prime := by
  refine prime_of_large_factor hn hD hSquare ?_
  intro q hq hDiv
  obtain ⟨z, hz, hDvd⟩ := (Prime.dvd_prod_iff hq.prime).mp hDiv
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
  have hEq := (Nat.prime_dvd_prime_iff_eq hq (hPrime r hr)).mp (hq.dvd_of_dvd_pow hDvd)
  exact ⟨a, hOne, hEq.symm ▸ hUnit r hr⟩

/-- Witness unit test expressed through an ordinary integer residue. -/
theorem unit_of_coprime_residue {n a k r : ℕ}
    (hCast : (a : ZMod n)^k = (r : ZMod n))
    (hr : 0 < r) (hR : (r-1).Coprime n) :
    IsUnit ((a : ZMod n)^k-1) := by
  rw [hCast]
  simpa only [Nat.cast_sub (show 1 ≤ r from hr), Nat.cast_one] using
    (ZMod.isUnit_iff_coprime _ _).mpr hR

#print axioms prime_of_large_factor
#print axioms prime_from_partial_factor_list
#print axioms unit_of_coprime_residue


/-- Repeated squaring with reduction after each multiplication. -/
def modularPow (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | bits+1, exponent =>
    let lower := modularPow n a bits (exponent/2)
    let square := (lower*lower) % n
    if exponent % 2 = 0 then square else (square*a) % n

theorem cast_modularPow (n a bits exponent : ℕ) (h : exponent < 2^bits) :
    (modularPow n a bits exponent : ZMod n) = (a : ZMod n)^exponent := by
  induction bits generalizing exponent with
  | zero =>
    have h0 : exponent = 0 := by simpa using h
    subst exponent
    simp [modularPow, ZMod.natCast_mod]
  | succ bits ih =>
    have hHalf : exponent/2 < 2^bits := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by simpa only [pow_succ] using h)
    have hLower := ih _ hHalf
    have hExp : (a : ZMod n)^exponent =
        ((a : ZMod n)^(exponent/2))^2 * (a : ZMod n)^(exponent%2) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      simpa only [Nat.mul_comm] using (Nat.div_add_mod exponent 2).symm
    rw [hExp]
    by_cases hEven : exponent%2 = 0
    · simp only [modularPow, hEven, if_true, ZMod.natCast_mod, Nat.cast_mul,
        hLower, pow_zero, mul_one, pow_two]
    · have hOdd : exponent%2 = 1 := by
        have := Nat.mod_lt exponent (by decide : 0 < 2)
        omega
      simp only [modularPow, hOdd, one_ne_zero, if_false, ZMod.natCast_mod,
        Nat.cast_mul, hLower, pow_one, pow_two]

theorem pow_eq_of_modularPow {n a bits exponent residue : ℕ} (h : exponent < 2^bits)
    (hr : modularPow n a bits exponent = residue) :
    (a : ZMod n)^exponent = (residue : ZMod n) := by
  rw [← cast_modularPow n a bits exponent h, hr]

#print axioms pow_eq_of_modularPow



/- The candidate divisors come from FactorDB. Every primality and
   modular computation below is checked by the Lean kernel. -/

set_option maxRecDepth 4096 in
private theorem prime_307 : Nat.Prime 307 := by norm_num
set_option maxRecDepth 4096 in
private theorem prime_373 : Nat.Prime 373 := by norm_num
set_option maxRecDepth 4096 in
private theorem prime_463 : Nat.Prime 463 := by norm_num
set_option maxRecDepth 4096 in
private theorem prime_1117 : Nat.Prime 1117 := by norm_num
set_option maxRecDepth 4096 in
private theorem prime_1193 : Nat.Prime 1193 := by norm_num
set_option maxRecDepth 4096 in
private theorem prime_1613 : Nat.Prime 1613 := by norm_num
set_option maxRecDepth 4096 in
private theorem prime_4327 : Nat.Prime 4327 := by norm_num
set_option maxRecDepth 4096 in
private theorem prime_5059 : Nat.Prime 5059 := by norm_num
set_option maxRecDepth 4096 in
private theorem prime_6977 : Nat.Prime 6977 := by norm_num
set_option maxRecDepth 4096 in
private theorem prime_29683 : Nat.Prime 29683 := by norm_num
set_option maxRecDepth 4096 in
private theorem prime_37123 : Nat.Prime 37123 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem prime_11754469 : Nat.Prime 11754469 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 11754469) [(29683, 1)]
  · decide
  · decide
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_29683
  · rw [show (11754469 - 1 : ℕ) = 11754468 by decide]
    have h := pow_eq_of_modularPow (n := 11754469) (a := 2) (bits := 24)
      (exponent := 11754468) (residue := 1) (by decide) (by decide +kernel)
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · change IsUnit (((2 : ℕ) : ZMod 11754469) ^ ((11754469 - 1) / 29683) - 1)
      rw [show (11754469 - 1 : ℕ) / 29683 = 396 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 11754469) (a := 2) (bits := 9)
          (exponent := 396) (residue := 615361) (by decide) (by decide +kernel))
        (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem prime_67810837 : Nat.Prime 67810837 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 67810837) [(5059, 1), (1117, 1)]
  · decide
  · decide
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_5059
    · exact prime_1117
  · rw [show (67810837 - 1 : ℕ) = 67810836 by decide]
    have h := pow_eq_of_modularPow (n := 67810837) (a := 2) (bits := 27)
      (exponent := 67810836) (residue := 1) (by decide) (by decide +kernel)
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 67810837) ^ ((67810837 - 1) / 5059) - 1)
      rw [show (67810837 - 1 : ℕ) / 5059 = 13404 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 67810837) (a := 2) (bits := 14)
          (exponent := 13404) (residue := 33248321) (by decide) (by decide +kernel))
        (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 67810837) ^ ((67810837 - 1) / 1117) - 1)
      rw [show (67810837 - 1 : ℕ) / 1117 = 60708 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 67810837) (a := 2) (bits := 16)
          (exponent := 60708) (residue := 6889621) (by decide) (by decide +kernel))
        (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem prime_92987231 : Nat.Prime 92987231 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 92987231) [(4327, 1), (307, 1)]
  · decide
  · decide
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_4327
    · exact prime_307
  · rw [show (92987231 - 1 : ℕ) = 92987230 by decide]
    have h := pow_eq_of_modularPow (n := 92987231) (a := 2) (bits := 27)
      (exponent := 92987230) (residue := 1) (by decide) (by decide +kernel)
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 92987231) ^ ((92987231 - 1) / 4327) - 1)
      rw [show (92987231 - 1 : ℕ) / 4327 = 21490 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 92987231) (a := 2) (bits := 15)
          (exponent := 21490) (residue := 13824779) (by decide) (by decide +kernel))
        (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 92987231) ^ ((92987231 - 1) / 307) - 1)
      rw [show (92987231 - 1 : ℕ) / 307 = 302890 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 92987231) (a := 2) (bits := 19)
          (exponent := 302890) (residue := 11210602) (by decide) (by decide +kernel))
        (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem prime_11880396653 : Nat.Prime 11880396653 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 11880396653) [(1613, 1), (463, 1)]
  · decide
  · decide
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_1613
    · exact prime_463
  · rw [show (11880396653 - 1 : ℕ) = 11880396652 by decide]
    have h := pow_eq_of_modularPow (n := 11880396653) (a := 2) (bits := 34)
      (exponent := 11880396652) (residue := 1) (by decide) (by decide +kernel)
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 11880396653) ^ ((11880396653 - 1) / 1613) - 1)
      rw [show (11880396653 - 1 : ℕ) / 1613 = 7365404 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 11880396653) (a := 2) (bits := 23)
          (exponent := 7365404) (residue := 6909271115) (by decide) (by decide +kernel))
        (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 11880396653) ^ ((11880396653 - 1) / 463) - 1)
      rw [show (11880396653 - 1 : ℕ) / 463 = 25659604 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 11880396653) (a := 2) (bits := 25)
          (exponent := 25659604) (residue := 4359867439) (by decide) (by decide +kernel))
        (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem prime_23760793307 : Nat.Prime 23760793307 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 23760793307) [(11880396653, 1)]
  · decide
  · decide
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_11880396653
  · rw [show (23760793307 - 1 : ℕ) = 23760793306 by decide]
    have h := pow_eq_of_modularPow (n := 23760793307) (a := 2) (bits := 35)
      (exponent := 23760793306) (residue := 1) (by decide) (by decide +kernel)
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · change IsUnit (((2 : ℕ) : ZMod 23760793307) ^ ((23760793307 - 1) / 11880396653) - 1)
      rw [show (23760793307 - 1 : ℕ) / 11880396653 = 2 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 23760793307) (a := 2) (bits := 2)
          (exponent := 2) (residue := 4) (by decide) (by decide +kernel))
        (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem prime_1507962899249 : Nat.Prime 1507962899249 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 1507962899249) [(6977, 1), (1193, 1)]
  · decide
  · decide
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_6977
    · exact prime_1193
  · rw [show (1507962899249 - 1 : ℕ) = 1507962899248 by decide]
    have h := pow_eq_of_modularPow (n := 1507962899249) (a := 2) (bits := 41)
      (exponent := 1507962899248) (residue := 1) (by decide) (by decide +kernel)
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 1507962899249) ^ ((1507962899249 - 1) / 6977) - 1)
      rw [show (1507962899249 - 1 : ℕ) / 6977 = 216133424 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 1507962899249) (a := 2) (bits := 28)
          (exponent := 216133424) (residue := 705536886714) (by decide) (by decide +kernel))
        (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 1507962899249) ^ ((1507962899249 - 1) / 1193) - 1)
      rw [show (1507962899249 - 1 : ℕ) / 1193 = 1264009136 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 1507962899249) (a := 2) (bits := 31)
          (exponent := 1264009136) (residue := 1042222651801) (by decide) (by decide +kernel))
        (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem prime_11577087997483997 : Nat.Prime 11577087997483997 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 11577087997483997) [(11754469, 1), (373, 1)]
  · decide
  · decide
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_11754469
    · exact prime_373
  · rw [show (11577087997483997 - 1 : ℕ) = 11577087997483996 by decide]
    have h := pow_eq_of_modularPow (n := 11577087997483997) (a := 2) (bits := 54)
      (exponent := 11577087997483996) (residue := 1) (by decide) (by decide +kernel)
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 11577087997483997) ^ ((11577087997483997 - 1) / 11754469) - 1)
      rw [show (11577087997483997 - 1 : ℕ) / 11754469 = 984909484 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 11577087997483997) (a := 2) (bits := 30)
          (exponent := 984909484) (residue := 2609528428042575) (by decide) (by decide +kernel))
        (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 11577087997483997) ^ ((11577087997483997 - 1) / 373) - 1)
      rw [show (11577087997483997 - 1 : ℕ) / 373 = 31037769430252 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 11577087997483997) (a := 2) (bits := 45)
          (exponent := 31037769430252) (residue := 10312829085873468) (by decide) (by decide +kernel))
        (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem prime_13928006777524033 : Nat.Prime 13928006777524033 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 13928006777524033) [(23760793307, 1)]
  · decide
  · decide
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_23760793307
  · rw [show (13928006777524033 - 1 : ℕ) = 13928006777524032 by decide]
    have h := pow_eq_of_modularPow (n := 13928006777524033) (a := 2) (bits := 54)
      (exponent := 13928006777524032) (residue := 1) (by decide) (by decide +kernel)
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · change IsUnit (((2 : ℕ) : ZMod 13928006777524033) ^ ((13928006777524033 - 1) / 23760793307) - 1)
      rw [show (13928006777524033 - 1 : ℕ) / 23760793307 = 586176 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 13928006777524033) (a := 2) (bits := 20)
          (exponent := 586176) (residue := 10414895550444439) (by decide) (by decide +kernel))
        (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem prime_60452299526829977341 : Nat.Prime 60452299526829977341 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 60452299526829977341) [(67810837, 1), (37123, 1)]
  · decide
  · decide
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_67810837
    · exact prime_37123
  · rw [show (60452299526829977341 - 1 : ℕ) = 60452299526829977340 by decide]
    have h := pow_eq_of_modularPow (n := 60452299526829977341) (a := 2) (bits := 66)
      (exponent := 60452299526829977340) (residue := 1) (by decide) (by decide +kernel)
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 60452299526829977341) ^ ((60452299526829977341 - 1) / 67810837) - 1)
      rw [show (60452299526829977341 - 1 : ℕ) / 67810837 = 891484343820 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 60452299526829977341) (a := 2) (bits := 40)
          (exponent := 891484343820) (residue := 39446737231474163981) (by decide) (by decide +kernel))
        (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 60452299526829977341) ^ ((60452299526829977341 - 1) / 37123) - 1)
      rw [show (60452299526829977341 - 1 : ℕ) / 37123 = 1628432495402580 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 60452299526829977341) (a := 2) (bits := 51)
          (exponent := 1628432495402580) (residue := 5264223215357098349) (by decide) (by decide +kernel))
        (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem prime_21283620033217629539178799361 : Nat.Prime 21283620033217629539178799361 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 21283620033217629539178799361) [(60452299526829977341, 1)]
  · decide
  · decide
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_60452299526829977341
  · rw [show (21283620033217629539178799361 - 1 : ℕ) = 21283620033217629539178799360 by decide]
    have h := pow_eq_of_modularPow (n := 21283620033217629539178799361) (a := 2) (bits := 95)
      (exponent := 21283620033217629539178799360) (residue := 1) (by decide) (by decide +kernel)
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · change IsUnit (((2 : ℕ) : ZMod 21283620033217629539178799361) ^ ((21283620033217629539178799361 - 1) / 60452299526829977341) - 1)
      rw [show (21283620033217629539178799361 - 1 : ℕ) / 60452299526829977341 = 352072960 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 21283620033217629539178799361) (a := 2) (bits := 29)
          (exponent := 352072960) (residue := 19747354017883994057639617213) (by decide) (by decide +kernel))
        (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem prime_3659233404740477018363752843393 : Nat.Prime 3659233404740477018363752843393 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 3659233404740477018363752843393) [(1507962899249, 1), (92987231, 1)]
  · decide
  · decide
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_1507962899249
    · exact prime_92987231
  · rw [show (3659233404740477018363752843393 - 1 : ℕ) = 3659233404740477018363752843392 by decide]
    have h := pow_eq_of_modularPow (n := 3659233404740477018363752843393) (a := 2) (bits := 102)
      (exponent := 3659233404740477018363752843392) (residue := 1) (by decide) (by decide +kernel)
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 3659233404740477018363752843393) ^ ((3659233404740477018363752843393 - 1) / 1507962899249) - 1)
      rw [show (3659233404740477018363752843393 - 1 : ℕ) / 1507962899249 = 2426607051514900608 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 3659233404740477018363752843393) (a := 2) (bits := 62)
          (exponent := 2426607051514900608) (residue := 777892406434970886684777043739) (by decide) (by decide +kernel))
        (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 3659233404740477018363752843393) ^ ((3659233404740477018363752843393 - 1) / 92987231) - 1)
      rw [show (3659233404740477018363752843393 - 1 : ℕ) / 92987231 = 39351998821649792092032 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 3659233404740477018363752843393) (a := 2) (bits := 76)
          (exponent := 39351998821649792092032) (residue := 972555100511196648815287242216) (by decide) (by decide +kernel))
        (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem prime_18827439198518071411905641432717 : Nat.Prime 18827439198518071411905641432717 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 18827439198518071411905641432717) [(11577087997483997, 1)]
  · decide
  · decide
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_11577087997483997
  · rw [show (18827439198518071411905641432717 - 1 : ℕ) = 18827439198518071411905641432716 by decide]
    have h := pow_eq_of_modularPow (n := 18827439198518071411905641432717) (a := 2) (bits := 104)
      (exponent := 18827439198518071411905641432716) (residue := 1) (by decide) (by decide +kernel)
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · change IsUnit (((2 : ℕ) : ZMod 18827439198518071411905641432717) ^ ((18827439198518071411905641432717 - 1) / 11577087997483997) - 1)
      rw [show (18827439198518071411905641432717 - 1 : ℕ) / 11577087997483997 = 1626267261906428 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 18827439198518071411905641432717) (a := 2) (bits := 51)
          (exponent := 1626267261906428) (residue := 8203287830751782037356378236925) (by decide) (by decide +kernel))
        (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem prime_18074341630577348555429415775408321 : Nat.Prime 18074341630577348555429415775408321 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 18074341630577348555429415775408321) [(18827439198518071411905641432717, 1)]
  · decide
  · decide
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_18827439198518071411905641432717
  · rw [show (18074341630577348555429415775408321 - 1 : ℕ) = 18074341630577348555429415775408320 by decide]
    have h := pow_eq_of_modularPow (n := 18074341630577348555429415775408321) (a := 2) (bits := 114)
      (exponent := 18074341630577348555429415775408320) (residue := 1) (by decide) (by decide +kernel)
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · change IsUnit (((2 : ℕ) : ZMod 18074341630577348555429415775408321) ^ ((18074341630577348555429415775408321 - 1) / 18827439198518071411905641432717) - 1)
      rw [show (18074341630577348555429415775408321 - 1 : ℕ) / 18827439198518071411905641432717 = 960 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 18074341630577348555429415775408321) (a := 2) (bits := 10)
          (exponent := 960) (residue := 9990835270153929091642664111360788) (by decide) (by decide +kernel))
        (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem prime_eleven_r97_factor : Nat.Prime 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361) [(18074341630577348555429415775408321, 1), (3659233404740477018363752843393, 1), (21283620033217629539178799361, 1), (13928006777524033, 1)]
  · decide
  · decide
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact prime_18074341630577348555429415775408321
    · exact prime_3659233404740477018363752843393
    · exact prime_21283620033217629539178799361
    · exact prime_13928006777524033
  · rw [show (87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361 - 1 : ℕ) = 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447360 by decide]
    have h := pow_eq_of_modularPow (n := 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361) (a := 2) (bits := 665)
      (exponent := 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447360) (residue := 1) (by decide) (by decide +kernel)
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361) ^ ((87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361 - 1) / 18074341630577348555429415775408321) - 1)
      rw [show (87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361 - 1 : ℕ) / 18074341630577348555429415775408321 = 4861369178754542698645756759355158225752389532189701341444590372565359004954967025854740313660860245652137864587016636367084588522479171573317935072367580184460396160 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361) (a := 2) (bits := 551)
          (exponent := 4861369178754542698645756759355158225752389532189701341444590372565359004954967025854740313660860245652137864587016636367084588522479171573317935072367580184460396160) (residue := 42951978762726176240326187250563168584459383895487946612877359820903653436507319934134685086407332073224595426774656145659271890596449303161874683906204212946213983999259671046732547188518583725907741) (by decide) (by decide +kernel))
        (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361) ^ ((87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361 - 1) / 3659233404740477018363752843393) - 1)
      rw [show (87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361 - 1 : ℕ) / 3659233404740477018363752843393 = 24012146154803850477006838819496810998485471955544660970328760716003642434903138183993173292671920866155994833078844408134132505333344994680673461818278023640034951931520 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361) (a := 2) (bits := 563)
          (exponent := 24012146154803850477006838819496810998485471955544660970328760716003642434903138183993173292671920866155994833078844408134132505333344994680673461818278023640034951931520) (residue := 8497055563776079060178418477340042390575517842722121951964797503693948955242167220316245897029265273558565476425002302713930249261707717513733027863049186584349163826979516728120660596424454443371180) (by decide) (by decide +kernel))
        (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361) ^ ((87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361 - 1) / 21283620033217629539178799361) - 1)
      rw [show (87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361 - 1 : ℕ) / 21283620033217629539178799361 = 4128341287433018237746309400298740444256622042635900681006456937822246849600278771707761708734918035461756103506204709272708476892623531009010428377291636217430640398853760 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361) (a := 2) (bits := 571)
          (exponent := 4128341287433018237746309400298740444256622042635900681006456937822246849600278771707761708734918035461756103506204709272708476892623531009010428377291636217430640398853760) (residue := 10407898040148415666704204561544213951678656970594396717174875257417881509113914433527178679109818148744535244076988826802728258888780966737320101461625208196823083377842139733946185504114912033348753) (by decide) (by decide +kernel))
        (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361) ^ ((87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361 - 1) / 13928006777524033) - 1)
      rw [show (87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361 - 1 : ℕ) / 13928006777524033 = 6308587347254917204378994576166583189498115302148987592821757758989298295796788363182601989693746362462636442462631092334581794518522275532658662438009936025693442098363356542401889920 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361) (a := 2) (bits := 611)
          (exponent := 6308587347254917204378994576166583189498115302148987592821757758989298295796788363182601989693746362462636442462631092334581794518522275532658662438009936025693442098363356542401889920) (residue := 9193794626386346271739438840903252660270884695426831538953244030851779260168830348777290020759571626156519746933811975728588064653484828915863234147872303325170244829822082175162657993097003499969553) (by decide) (by decide +kernel))
        (by decide) (by decide)

#print axioms prime_eleven_r97_factor

end Erdos1052Pocklington
