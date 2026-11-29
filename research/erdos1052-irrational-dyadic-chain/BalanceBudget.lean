import Mathlib

/-! Prime-power resonance and the charged-edge budget in the stripped balance. -/

namespace Erdos1052Unary

open Finset

private theorem two_power_valuation {r : ℕ} (hr : r.Prime) (h2 : r ≠ 2) (k : ℕ) :
    (2 ^ k).factorization r = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro h
  exact h2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))

private theorem successor_valuation_zero {r : ℕ} (hr : r.Prime) :
    (r + 1).factorization r = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro h
  have hd := Nat.dvd_sub h (dvd_refl r)
  have he : r + 1 - r = 1 := by omega
  exact hr.not_dvd_one (he ▸ hd)

/-- With one kernel prime, resonance is exactly the first power of a Mersenne prime. -/
theorem resonance_prime_power_iff {r e k : ℕ} (hr : r.Prime) (h2 : r ≠ 2) (he : 0 < e) :
    (∃ A : Finset ℕ, A ⊆ (r ^ e).primeFactors ∧
      2 ^ k * (∏ q ∈ A, q) = r ^ e * (∏ q ∈ A, (q + 1))) ↔
      e = 1 ∧ r + 1 = 2 ^ k := by
  have hF : (r ^ e).primeFactors = {r} := by rw [Nat.primeFactors_pow r he.ne', hr.primeFactors]
  have hpow : (r ^ e).factorization r = e := by simp [hr.factorization_pow]
  constructor
  · rintro ⟨A, hA, hbal⟩
    rw [hF, subset_singleton_iff] at hA
    rcases hA with rfl | rfl
    · simp only [prod_empty, mul_one] at hbal
      have hd : r ∣ 2 ^ k := hbal ▸ dvd_pow_self r he.ne'
      exact (h2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hd))).elim
    · rw [prod_singleton, prod_singleton] at hbal
      have hv := congrArg (fun x : ℕ => x.factorization r) hbal
      rw [Nat.factorization_mul (by positivity) hr.ne_zero,
        Nat.factorization_mul (pow_ne_zero _ hr.ne_zero) (Nat.succ_ne_zero r),
        Finsupp.add_apply, Finsupp.add_apply, two_power_valuation hr h2, hr.factorization_self,
        hpow, successor_valuation_zero hr] at hv
      have he1 : e = 1 := by omega
      refine ⟨he1, Nat.eq_of_mul_eq_mul_left hr.pos ?_⟩
      simpa [he1, mul_comm] using hbal.symm
  · rintro ⟨rfl, hM⟩
    refine ⟨{r}, ?_, ?_⟩
    · simpa only [hF] using (show ({r} : Finset ℕ) ⊆ {r} from fun _ h => h)
    · simp only [pow_one, prod_singleton, hM, mul_comm]

/-- Only the fixed kernel valuation can pay for charged ordinary vertices. -/
theorem charged_total {r e a b : ℕ} {T : Finset ℕ}
    (hr : r.Prime) (h2 : r ≠ 2) (hT : ∀ q ∈ T, q.Prime ∧ q ≠ r)
    (hbal : (2 ^ a + 1) * (∏ q ∈ T, (q + 1)) = 2 ^ b * r ^ e * (∏ q ∈ T, q)) :
    (∑ q ∈ T, (q + 1).factorization r) ≤ e := by
  have hQ (q : ℕ) (hq : q ∈ T) : q ≠ 0 := (hT q hq).1.ne_zero
  have hP : (∏ q ∈ T, q) ≠ 0 := prod_ne_zero_iff.mpr hQ
  have hN (q : ℕ) (_ : q ∈ T) : q + 1 ≠ 0 := Nat.succ_ne_zero q
  have hprodN : (∏ q ∈ T, (q + 1)) ≠ 0 := prod_ne_zero_iff.mpr hN
  have h2pow : (2 ^ b : ℕ) ≠ 0 := pow_ne_zero _ (by decide)
  have hrpow : (r ^ e) ≠ 0 := pow_ne_zero _ hr.ne_zero
  have hdvd : (∏ q ∈ T, (q + 1)) ∣ 2 ^ b * r ^ e * (∏ q ∈ T, q) :=
    hbal ▸ dvd_mul_left _ _
  have hle := Nat.factorization_le_factorization_of_dvd_right (a := r)
    hdvd hprodN (mul_ne_zero (mul_ne_zero h2pow hrpow) hP)
  have hR : (r ^ e).factorization r = e := by simp [hr.factorization_pow]
  have hOrd : (∏ q ∈ T, q).factorization r = 0 := by
    rw [Nat.factorization_prod_apply hQ]
    apply sum_eq_zero
    intro q hq
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    exact (hT q hq).2 ((Nat.prime_dvd_prime_iff_eq hr (hT q hq).1).mp h).symm
  rw [Nat.factorization_prod_apply hN, Nat.factorization_mul (mul_ne_zero h2pow hrpow) hP,
    Nat.factorization_mul h2pow hrpow, Finsupp.add_apply, Finsupp.add_apply,
    two_power_valuation hr h2, hR, hOrd] at hle
  simpa using hle

theorem charged_vertex_count {r e : ℕ} {T : Finset ℕ} (hr : r.Prime)
    (budget : (∑ q ∈ T, (q + 1).factorization r) ≤ e) :
    (T.filter (fun q => r ∣ q + 1)).card ≤ e := by
  let S := T.filter (fun q => r ∣ q + 1)
  calc
    S.card = ∑ _q ∈ S, (1 : ℕ) := by simp
    _ ≤ ∑ q ∈ S, (q + 1).factorization r := by
      apply sum_le_sum
      intro q hq
      exact (hr.factorization_pos_of_dvd (Nat.succ_ne_zero q) (mem_filter.mp hq).2)
    _ ≤ ∑ q ∈ T, (q + 1).factorization r :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ e := budget

/-- A finite product over odd primes misses the stripped rational target
`2d/2^k` whenever that target is greater than one. -/
theorem finite_product_ne_balance {d k : ℕ} {T : Finset ℕ}
    (hT : ∀ q ∈ T, q.Prime ∧ q ≠ 2) (hdk : 2^k < 2*d) :
    2^k * (∏ q ∈ T, (q+1)) ≠ 2*d * (∏ q ∈ T, q) := by
  intro h
  by_cases hNE : T.Nonempty
  · let m := T.max' hNE
    have hm := T.max'_mem hNE
    obtain ⟨hmP, hm2⟩ := hT m hm
    have hd : m ∣ 2*d * (∏ q ∈ T, q) :=
      dvd_mul_of_dvd_right (dvd_prod_of_mem (fun q : ℕ => q) hm) _
    rw [← h] at hd
    have hdprod := (hmP.dvd_mul.mp hd).resolve_left (fun hpow =>
      hm2 ((Nat.prime_dvd_prime_iff_eq hmP Nat.prime_two).mp (hmP.dvd_of_dvd_pow hpow)))
    obtain ⟨q, hq, hdiv⟩ :=
      (hmP.prime.dvd_finsetProd_iff (fun q : ℕ => q+1)).mp hdprod
    have hqle : q ≤ m := T.le_max' q hq
    have hmle := Nat.le_of_dvd (Nat.succ_pos q) hdiv
    by_cases he : q+1 = m
    · have ho := Nat.odd_iff.mp (hmP.odd_of_ne_two hm2)
      have hqo := Nat.odd_iff.mp ((hT q hq).1.odd_of_ne_two (hT q hq).2)
      omega
    · have he' : q+1 = m+1 := by omega
      rw [he'] at hdiv
      have hd1 := Nat.dvd_sub hdiv (dvd_refl m)
      exact hmP.not_dvd_one (by simpa using hd1)
  · have h0 := not_nonempty_iff_eq_empty.mp hNE
    simp only [h0, prod_empty, mul_one] at h
    omega

#print axioms resonance_prime_power_iff
#print axioms charged_total
#print axioms charged_vertex_count
#print axioms finite_product_ne_balance

end Erdos1052Unary
