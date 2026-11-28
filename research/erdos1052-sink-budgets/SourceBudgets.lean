import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib

/-! Valuation budgets for simple primes whose successors have no simple odd divisor. -/

namespace Erdos1052SinkBudgets

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

/-- The total contribution at each prime from all unitary components. -/
theorem successor_valuation_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (p : ℕ) :
    (∑ q ∈ n.primeFactors, (1+q^n.factorization q).factorization p) =
      (2 : ℕ).factorization p + n.factorization p := by
  have hNZ (q : ℕ) (_ : q ∈ n.primeFactors) : 1+q^n.factorization q ≠ 0 := by omega
  rw [← Nat.factorization_prod_apply hNZ, prod_eq_two_mul h,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) h.2.ne', Finsupp.add_apply]

theorem two_valuation_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (∑ q ∈ n.primeFactors, (1+q^n.factorization q).factorization 2) =
      padicValNat 2 n + 1 := by
  rw [successor_valuation_balance h, Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_def _ Nat.prime_two, add_comm]

theorem simple_complement_characterization {n q : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) :
    q ∈ n.primeFactors \ insert 2 S ↔
      q ∈ n.primeFactors ∧ q ≠ 2 ∧ n.factorization q = 1 := by
  simp only [mem_sdiff, mem_insert, not_or]
  constructor
  · rintro ⟨hq, h2, hNot⟩
    obtain ⟨hp, hd, hn⟩ := Nat.mem_primeFactors.mp hq
    have hPositive := hp.factorization_pos_of_dvd hn hd
    refine ⟨hq, h2, ?_⟩
    by_contra hEq
    exact hNot ((hS q).mpr ⟨hp, h2, (hp.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩)
  · rintro ⟨hq, h2, he⟩
    refine ⟨hq, h2, fun hMem => ?_⟩
    obtain ⟨hp, _, hd⟩ := (hS q).mp hMem
    have hTwo := (hp.pow_dvd_iff_le_factorization (Nat.mem_primeFactors.mp hq).2.2).mp hd
    omega

private theorem odd_successor_prime_of_not_power {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2)
    (hPower : 1+q ≠ 2^(1+q).factorization 2) :
    ∃ p, p.Prime ∧ p ≠ 2 ∧ p ∣ 1+q := by
  classical
  by_contra! hNone
  have hOdd := hq.odd_of_ne_two h2
  have hDvd : 2 ∣ 1+q := by
    rw [add_comm, ← even_iff_two_dvd]
    exact hOdd.add_one
  have hSupport : (1+q).primeFactors = {2} := by
    ext p
    rw [mem_singleton]
    constructor
    · intro hp
      obtain ⟨hPrime, hPdvd, _⟩ := Nat.mem_primeFactors.mp hp
      by_contra hNe
      exact hNone p hPrime hNe hPdvd
    · rintro rfl
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hDvd, by omega⟩
  have hCanonical := Nat.prod_factorization_pow_eq_self (by omega : 1+q ≠ 0)
  rw [Nat.prod_factorization_eq_prod_primeFactors, hSupport, prod_singleton] at hCanonical
  exact hPower hCanonical.symm

private theorem repeated_successor_factor {n q : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hq : q ∈ n.primeFactors \ insert 2 S)
    (hNoSimple : ((n.primeFactors \ insert 2 S).filter fun p => p ∣ 1+q).card=0)
    (hPower : 1+q ≠ 2^(1+q).factorization 2) :
    ∃ p ∈ S, p ∣ 1+q := by
  obtain ⟨hqPrimeFactors, hq2, he⟩ := (simple_complement_characterization hS).mp hq
  obtain ⟨p, hp, hp2, hpD⟩ :=
    odd_successor_prime_of_not_power (Nat.prime_of_mem_primeFactors hqPrimeFactors) hq2 hPower
  have hTerm : p ∣ 1+q^n.factorization q := by simpa only [he, pow_one] using hpD
  have hProduct : p ∣ 2*n := by
    rw [← prod_eq_two_mul h]
    exact hTerm.trans (dvd_prod_of_mem (fun r => 1+r^n.factorization r) hqPrimeFactors)
  have hpN : p ∣ n :=
    ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).dvd_of_dvd_mul_left hProduct
  have hpPF := Nat.mem_primeFactors.mpr ⟨hp, hpN, h.2.ne'⟩
  refine ⟨p, ?_, hpD⟩
  by_contra hpS
  have hpT : p ∈ n.primeFactors \ insert 2 S :=
    mem_sdiff.mpr ⟨hpPF, fun hq => (mem_insert.mp hq).elim hp2 hpS⟩
  have hMem : p ∈ (n.primeFactors \ insert 2 S).filter (fun r => r ∣ 1+q) :=
    mem_filter.mpr ⟨hpT, hpD⟩
  exact (card_pos.mpr ⟨p, hMem⟩).ne' hNoSimple

/-- Every non-Mersenne simple prime with no simple successor uses at
least one of the valuations available at a repeated prime. -/
theorem non_mersenne_sinks_le_repeated_exponents {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) :
    let T := n.primeFactors \ insert 2 S
    (T.filter fun q => ((T.filter fun p => p ∣ 1+q).card=0) ∧
      1+q ≠ 2^(1+q).factorization 2).card ≤ ∑ p ∈ S, n.factorization p := by
  classical
  let T := n.primeFactors \ insert 2 S
  let Q := T.filter fun q => ((T.filter fun p => p ∣ 1+q).card=0) ∧
    1+q ≠ 2^(1+q).factorization 2
  let w (q p : ℕ) := (1+q^n.factorization q).factorization p
  have hRow (q : ℕ) (hq : q ∈ Q) : 1 ≤ ∑ p ∈ S, w q p := by
    obtain ⟨hqT, hNo, hPower⟩ := mem_filter.mp hq
    obtain ⟨p, hpS, hpD⟩ := repeated_successor_factor h hS hqT hNo hPower
    have he := ((simple_complement_characterization hS).mp hqT).2.2
    have hpD' : p ∣ 1+q^n.factorization q := by simpa only [he, pow_one] using hpD
    have hPos := ((hS p).mp hpS).1.factorization_pos_of_dvd (by omega) hpD'
    exact hPos.trans_le (single_le_sum (fun _ _ => Nat.zero_le _) hpS)
  have hQSub : Q ⊆ n.primeFactors := fun q hq => (mem_sdiff.mp (mem_filter.mp hq).1).1
  have hCol (p : ℕ) (hp : p ∈ S) : (∑ q ∈ Q, w q p) ≤ n.factorization p := by
    obtain ⟨hPrime, h2, _⟩ := (hS p).mp hp
    have hNoDvd : ¬ p ∣ 2 := fun hd =>
      h2 ((Nat.prime_dvd_prime_iff_eq hPrime Nat.prime_two).mp hd)
    have hBal := successor_valuation_balance h p
    rw [Nat.factorization_eq_zero_of_not_dvd hNoDvd, zero_add] at hBal
    rw [← hBal]
    exact sum_le_sum_of_subset_of_nonneg hQSub (fun _ _ _ => Nat.zero_le _)
  change Q.card ≤ ∑ p ∈ S, n.factorization p
  calc
    _ = ∑ q ∈ Q, (1 : ℕ) := card_eq_sum_ones _
    _ ≤ ∑ q ∈ Q, ∑ p ∈ S, w q p := sum_le_sum hRow
    _ = ∑ p ∈ S, ∑ q ∈ Q, w q p := sum_comm
    _ ≤ _ := sum_le_sum hCol

#print axioms successor_valuation_balance
#print axioms non_mersenne_sinks_le_repeated_exponents

end Erdos1052SinkBudgets
