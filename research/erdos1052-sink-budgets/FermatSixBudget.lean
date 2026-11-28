import SourceBudgets
import MersenneExponents

/-! The binary valuation constraint on extra Mersenne primes in the Fermat-six branch. -/

namespace Erdos1052SinkBudgets

open Finset

/-- In the specified small-prime branch, the additional simple
Mersenne primes consume a quadratic number of binary valuation units. -/
theorem branch_binary_budget_for_mersenne_extras {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hCard : 2 ≤ S.card)
    (hDen : ∀ z ∈ S, S.card+3 ≤ z)
    (hProd : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (hSmall : ∀ q, q.Prime → q ∣ n → q < 1899 → q = 2 ∨ q ∈ forcedSmallPrimes)
    (hForced : ∀ q ∈ forcedSmallPrimes, q ∣ n) :
    let T := n.primeFactors \ insert 2 S
    let M := T.filter fun q => q ∉ ({3, 7, 31} : Finset ℕ) ∧ 1+q=2^(1+q).factorization 2
    25+S.card+M.card^2+12*M.card ≤ padicValNat 2 n := by
  classical
  let T := n.primeFactors \ insert 2 S
  let M := T.filter fun q => q ∉ ({3, 7, 31} : Finset ℕ) ∧ 1+q=2^(1+q).factorization 2
  let W := forcedSmallPrimes
  let e (q : ℕ) := (1+q).factorization 2
  let v (q : ℕ) := (1+q^n.factorization q).factorization 2
  have hWData (q) (hq : q ∈ W) : q.Prime ∧ q ≠ 2 ∧ q < 1899 := by
    simp [W, forcedSmallPrimes] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hWPower (q) (hq : q ∈ W) : 1+q=2^e q → q ∈ ({3, 7, 31} : Finset ℕ) := by
    simp [W, forcedSmallPrimes] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hW : W ⊆ n.primeFactors := by
    intro q hq
    exact Nat.mem_primeFactors.mpr ⟨(hWData q hq).1, hForced q hq, h.2.ne'⟩
  have hWnotS (q) (hq : q ∈ W) : q ∉ S := by
    intro hqS
    have hFloor := admissible_prime_ge_2626 hCard hDen hProd hqS
    have hUp := (hWData q hq).2.2
    omega
  have hWT : W ⊆ T := by
    intro q hq
    exact mem_sdiff.mpr ⟨hW hq, fun hc => (mem_insert.mp hc).elim (hWData q hq).2.1 (hWnotS q hq)⟩
  have hMT : M ⊆ T := filter_subset _ _
  have hMP : M ⊆ n.primeFactors := fun q hq => (mem_sdiff.mp (hMT hq)).1
  have hMnotW (q) (hq : q ∈ M) : q ∉ W := by
    intro hqW
    obtain ⟨_, hNot, hPow⟩ := mem_filter.mp hq
    exact hNot (hWPower q hqW hPow)
  have hSsub : S ⊆ n.primeFactors := by
    intro q hq
    obtain ⟨hqPrime, _, hqSq⟩ := (hS q).mp hq
    exact Nat.mem_primeFactors.mpr ⟨hqPrime, (dvd_pow_self q (by decide)).trans hqSq, h.2.ne'⟩
  have hDistinct : Set.InjOn e (M : Set ℕ) := by
    intro q hq r hr he
    have hqPow : 1+q=2^e q := (mem_filter.mp hq).2.2
    have hrPow : 1+r=2^e r := (mem_filter.mp hr).2.2
    rw [he] at hqPow
    omega
  let E := M.image e
  have hECard : E.card = M.card := card_image_of_injOn hDistinct
  have hE (r) (hr : r ∈ E) : 13 ≤ r ∧ r%2=13%2 := by
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hr
    obtain ⟨hqPrime, hqDvd, _⟩ := Nat.mem_primeFactors.mp (hMP hq)
    have hPow : 1+q=2^e q := (mem_filter.mp hq).2.2
    have hLow :=
      extra_mersenne_exponent_ge_thirteen hqPrime hPow (hMnotW q hq) (hSmall q hqPrime hqDvd)
    have hMers : q = mersenne (e q) := by unfold mersenne; omega
    have hePrime := Nat.Prime.of_mersenne (hMers ▸ hqPrime)
    have heOdd := hePrime.odd_of_ne_two (by omega)
    exact ⟨hLow, Nat.odd_iff.mp heOdd⟩
  have hMerLower := sum_one_parity_lower E 13
    (fun r hr => (hE r hr).1) (fun r hr => (hE r hr).2)
  have hESum : (∑ r ∈ E, r) = ∑ q ∈ M, e q := sum_image hDistinct
  have hME : (∑ q ∈ M, v q) = ∑ q ∈ M, e q := by
    apply sum_congr rfl
    intro q hq
    have he := ((simple_complement_characterization hS).mp (hMT hq)).2.2
    simp only [v, e, he, pow_one]
  rw [hECard, hESum, ← hME] at hMerLower
  have hWVal : (∑ q ∈ W, v q) = 26 := calc
    _ = ∑ q ∈ W, e q := by
      apply sum_congr rfl
      intro q hq
      have he := ((simple_complement_characterization hS).mp (hWT hq)).2.2
      simp only [v, e, he, pow_one]
    _ = 26 := by decide +kernel
  have hSVal : S.card ≤ ∑ q ∈ S, v q := by
    rw [card_eq_sum_ones]
    apply sum_le_sum
    intro q hq
    obtain ⟨hP, h2, _⟩ := (hS q).mp hq
    have hOdd : Odd (q^n.factorization q) := (hP.odd_of_ne_two h2).pow
    have hDvd : 2 ∣ 1+q^n.factorization q := by
      rw [add_comm, ← even_iff_two_dvd]
      exact hOdd.add_one
    exact Nat.prime_two.factorization_pos_of_dvd (by omega) hDvd
  have hWM : Disjoint W M := disjoint_left.mpr fun q hqW hqM => hMnotW q hqM hqW
  have hUnionS : Disjoint (W ∪ M) S := by
    apply disjoint_left.mpr
    intro q hq hqS
    rcases mem_union.mp hq with hqW | hqM
    · exact hWnotS q hqW hqS
    · exact (mem_sdiff.mp (hMT hqM)).2 (mem_insert_of_mem hqS)
  have hAllSub : (W ∪ M) ∪ S ⊆ n.primeFactors := union_subset (union_subset hW hMP) hSsub
  have hTotal : 26+(∑ q ∈ M, v q)+(∑ q ∈ S, v q) ≤ padicValNat 2 n+1 := by
    have hLess := sum_le_sum_of_subset_of_nonneg (f := v) hAllSub (fun _ _ _ => Nat.zero_le _)
    have hBalance : (∑ q ∈ n.primeFactors, v q) = padicValNat 2 n+1 := two_valuation_balance h
    rwa [sum_union hUnionS, sum_union hWM, hWVal, hBalance] at hLess
  change 25+S.card+M.card^2+12*M.card ≤ padicValNat 2 n
  nlinarith only [hMerLower, hSVal, hTotal]

#print axioms branch_binary_budget_for_mersenne_extras

end Erdos1052SinkBudgets
