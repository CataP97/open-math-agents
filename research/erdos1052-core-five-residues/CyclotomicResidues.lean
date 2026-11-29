import SeedResidues

/-! A distinct residue-thirteen seed prime for each odd prime exponent divisor. -/

namespace Erdos1052CoreFiveResidues

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3 (two_mod_four_facts)

def seedBlock (q : ℕ) : ℕ := 1 + 2^(2*q)

theorem block_dvd_seed {a q : ℕ} (hMod : a % 4 = 2) (hDiv : q ∣ a / 2) :
    seedBlock q ∣ 1+2^a := by
  obtain ⟨k, hk⟩ := hDiv
  have hOdd : Odd (a/2) := Nat.odd_iff.mpr (by omega)
  rw [hk, Nat.odd_mul] at hOdd
  have hPower : a = 2*q*k := by
    have hEven : a = 2*(a/2) := by omega
    rw [hk, ← Nat.mul_assoc] at hEven
    exact hEven
  unfold seedBlock
  have hDivisor := hOdd.2.nat_add_dvd_pow_add_pow (x := 1) (y := 2^(2*q))
  rwa [one_pow, ← pow_mul, ← hPower] at hDivisor

private theorem block_has_five {q : ℕ} (hOdd : Odd q) : 5 ∣ seedBlock q := by
  have hMod : (2*q) % 4 = 2 := by
    have := Nat.odd_iff.mp hOdd
    omega
  simpa only [seedBlock, add_comm] using (two_mod_four_facts hMod).2.2.1

private theorem quotient_five_mod_eight {q : ℕ} (hQ : 2 ≤ q) (hFive : 5 ∣ seedBlock q) :
    (seedBlock q / 5) % 8 = 5 := by
  have hEq : 5*(seedBlock q/5) = seedBlock q := Nat.mul_div_cancel' hFive
  have hEight : 8 ∣ 2^(2*q) := pow_dvd_pow 2 (by omega : 3 ≤ 2*q)
  have hMod := congrArg (fun n : ℕ => n % 8) hEq
  change (5*(seedBlock q/5))%8 = (1+2^(2*q))%8 at hMod
  rw [Nat.mul_mod, Nat.add_mod, Nat.mod_eq_zero_of_dvd hEight] at hMod
  norm_num at hMod
  omega

private theorem exists_factor_not_one_mod_eight {b : ℕ} (hb : b ≠ 0) (hm : b % 8 = 5) :
    ∃ r ∈ b.primeFactors, r % 8 ≠ 1 := by
  by_contra! h
  have hOne : (∏ r ∈ b.primeFactors, (r : ZMod 8)^b.factorization r) = 1 := by
    apply prod_eq_one
    intro p hp
    have hCast : (p : ZMod 8) = 1 := (ZMod.natCast_eq_natCast_iff p 1 8).mpr (h p hp)
    rw [hCast, one_pow]
  have hB := congrArg (fun x : ℕ => (x : ZMod 8)) (prod_primeFactors_pow_self hb)
  push_cast at hB
  have hCast : (b : ZMod 8) = 5 := (ZMod.natCast_eq_natCast_iff b 5 8).mpr hm
  rw [hOne, hCast] at hB
  exact (by decide : (1 : ZMod 8) ≠ 5) hB

private theorem order_of_negative_four {q r : ℕ} (hq : q.Prime) (hqOdd : Odd q)
    (hr : r.Prime) (hr5 : r ≠ 5) (hDiv : r ∣ seedBlock q) :
    orderOf (-4 : ZMod r) = q := by
  let : Fact r.Prime := ⟨hr⟩
  have hZero := (ZMod.natCast_eq_zero_iff (seedBlock q) r).mpr hDiv
  simp only [seedBlock, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, pow_mul] at hZero
  have hPow : (4 : ZMod r)^q = -1 := by
    rw [show (2 : ZMod r)^2 = 4 by ring] at hZero
    linear_combination hZero
  have hOne : (-4 : ZMod r)^q = 1 := by rw [hqOdd.neg_pow, hPow, neg_neg]
  rcases (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hOne) with hOrd | hOrd
  · have hEq := orderOf_eq_one_iff.mp hOrd
    have h5 : (5 : ZMod r) = 0 := by linear_combination -hEq
    have hD := (ZMod.natCast_eq_zero_iff 5 r).mp h5
    exact False.elim (hr5 (((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hD).resolve_left hr.ne_one))
  · exact hOrd

/-- Every odd prime exponent divisor contributes a prime of residue
thirteen modulo twenty-four with the stated multiplicative order. -/
theorem exists_seed_prime_at_order {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hCore : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (hMod : padicValNat 2 n % 4 = 2) (hFive : ¬ 5 ∣ padicValNat 2 n)
    (hq : q.Prime) (hqOdd : Odd q) (hD : q ∣ padicValNat 2 n / 2) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 5 ∧ r ∣ seedBlock q ∧ r % 24 = 13 ∧
      orderOf (-4 : ZMod r) = q ∧ q ∣ r-1 := by
  let C := seedBlock q / 5
  have hBlock := block_dvd_seed hMod hD
  have hFiveBlock := block_has_five hqOdd
  have hEq : 5*C = seedBlock q := Nat.mul_div_cancel' hFiveBlock
  have hCNonzero : C ≠ 0 := by
    intro h
    have hBlockNonzero : seedBlock q ≠ 0 := by unfold seedBlock; positivity
    exact hBlockNonzero (by simpa only [h, Nat.mul_zero] using hEq.symm)
  have hC : C ∣ seedBlock q := ⟨5, by simpa only [mul_comm] using hEq.symm⟩
  have hModC := quotient_five_mod_eight hq.two_le hFiveBlock
  obtain ⟨r, hrMem, hr8⟩ := exists_factor_not_one_mod_eight hCNonzero hModC
  obtain ⟨hr, hrC, _⟩ := Nat.mem_primeFactors.mp hrMem
  have hrBlock := hrC.trans hC
  have hrFive : r ≠ 5 := by
    intro h
    subst r
    obtain ⟨d, hd⟩ := hrC
    have hdSquare : 5^2 ∣ seedBlock q := ⟨d, by rw [← hEq, hd]; ring⟩
    exact seed_five_not_squared hFive (hdSquare.trans hBlock)
  have hr12 := seed_prime_one_mod_twelve hn hCore hMod hFive hr hrFive (hrBlock.trans hBlock)
  have hr24 : r % 24 = 13 := by omega
  have hOrder := order_of_negative_four hq hqOdd hr hrFive hrBlock
  let : Fact r.Prime := ⟨hr⟩
  have hNonzero : (-4 : ZMod r) ≠ 0 := by
    intro h
    rw [h, orderOf_zero] at hOrder
    exact hq.ne_zero hOrder.symm
  have hOrderDvd := ZMod.orderOf_dvd_card_sub_one hNonzero
  exact ⟨r, hr, hrFive, hrBlock, hr24, hOrder, hOrder ▸ hOrderDvd⟩

/-- A large exponent divisor forces a seed prime of size at least twelve times
the divisor plus one. -/
theorem exists_large_seed_prime_at_order {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hCore : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (hMod : padicValNat 2 n % 4 = 2) (hFive : ¬ 5 ∣ padicValNat 2 n)
    (hq : q.Prime) (hq7 : 7 ≤ q) (hD : q ∣ padicValNat 2 n / 2) :
    ∃ r : ℕ, r.Prime ∧ r ∣ seedBlock q ∧ r % 24 = 13 ∧ 12*q+1 ≤ r := by
  obtain ⟨r, hr, _, hrD, hrMod, _, hrQ⟩ :=
    exists_seed_prime_at_order hn hCore hMod hFive hq (hq.odd_of_ne_two (by omega)) hD
  have hTwelve : 12 ∣ r-1 :=
    (Nat.modEq_iff_dvd' hr.one_lt.le).mp (show 1 ≡ r [MOD 12] by
      change 1 % 12 = r % 12
      omega)
  have hCoprime : q.Coprime 12 := (hq.coprime_iff_not_dvd).mpr (fun h => by
    have hMul : q ∣ 3*4 := h
    rcases hq.dvd_mul.mp hMul with h3 | h4
    · have := Nat.le_of_dvd (by decide : 0 < 3) h3
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 4) h4
      omega)
  have hProduct : 12*q ∣ r-1 := hCoprime.symm.mul_dvd_of_dvd_of_dvd hTwelve hrQ
  have hLarge := Nat.le_of_dvd (by omega : 0 < r-1) hProduct
  exact ⟨r, hr, hrD, hrMod, by omega⟩

/-- An observed seed divisor that is two modulo three excludes the
corresponding divisor of the half exponent. -/
theorem forbidden_half_exponent_divisor {n q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hCore : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (hMod : padicValNat 2 n % 4 = 2) (hFive : ¬ 5 ∣ padicValNat 2 n)
    (hr : r.Prime) (hr5 : r ≠ 5) (hr3 : r % 3 = 2) (hBad : r ∣ seedBlock q) :
    ¬ q ∣ padicValNat 2 n / 2 := by
  intro hDiv
  have hSeed := hBad.trans (block_dvd_seed hMod hDiv)
  have hTwelve := seed_prime_one_mod_twelve hn hCore hMod hFive hr hr5 hSeed
  omega

#print axioms forbidden_half_exponent_divisor
#print axioms exists_seed_prime_at_order
#print axioms exists_large_seed_prime_at_order

end Erdos1052CoreFiveResidues
