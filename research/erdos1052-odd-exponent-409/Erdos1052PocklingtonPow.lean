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

#print axioms Erdos1052Pocklington.prime_of_large_factor
#print axioms Erdos1052Pocklington.prime_from_partial_factor_list
#print axioms Erdos1052Pocklington.unit_of_coprime_residue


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

#print axioms Erdos1052Pocklington.pow_eq_of_modularPow


end Erdos1052Pocklington
