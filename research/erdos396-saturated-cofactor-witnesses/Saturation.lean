import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic

/-! Saturating the primes at most twice the window width in the Erdős 396 cofactor condition. -/

namespace Erdos396Saturation

def carries (p n : ℕ) : ℕ :=
  ((Finset.Icc 1 (Nat.log p (2 * n))).filter
    (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

def small (k n : ℕ) : Prop :=
  ∃ L : ℕ → ℕ, ∀ p : ℕ, p.Prime → p ≤ k + 1 →
    p ^ L p ∣ n + 1 ∧
    (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤ L p

def middle (k n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k →
    (n - i).factorization p ≤ carries p n

def tail (k n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
    (n - i).factorization p ≤ carries p ((n - i) / p ^ (n - i).factorization p)

def witness (k n : ℕ) : Prop :=
  k + 1 ≤ n ∧ small k n ∧ middle k n ∧ tail k n

theorem factorization_eq_of_pow_dvd_of_not_dvd {p n e : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hdvd : p ^ e ∣ n) (hnext : ¬ p ^ (e + 1) ∣ n) :
    n.factorization p = e := by
  have hlo := (hp.pow_dvd_iff_le_factorization hn).mp hdvd
  have hhi := mt (hp.pow_dvd_iff_le_factorization hn).mpr hnext
  omega

theorem factorization_sub_of_saturation {p a t L : ℕ}
    (hp : p.Prime) (ht : 0 < t) (hta : t < a)
    (ha : p ^ L ∣ a) (hL : t.factorization p < L) :
    (a - t).factorization p = t.factorization p := by
  have hbase : p ^ t.factorization p ∣ a :=
    (pow_dvd_pow p (le_of_lt hL)).trans ha
  have hnext : p ^ (t.factorization p + 1) ∣ a :=
    (pow_dvd_pow p (by omega : t.factorization p + 1 ≤ L)).trans ha
  refine factorization_eq_of_pow_dvd_of_not_dvd hp (by omega)
    (Nat.dvd_sub hbase (Nat.ordProj_dvd t p)) ?_
  intro hdiff
  have hcancel : a - (a - t) = t := by omega
  have hdiff' := Nat.dvd_sub hnext hdiff
  rw [hcancel] at hdiff'
  exact Nat.pow_succ_factorization_not_dvd ht.ne' hp hdiff'

theorem small_of_saturation {k n : ℕ} (hn : k + 1 ≤ n) (L : ℕ → ℕ)
    (hL : ∀ p : ℕ, p.Prime → p ≤ k + 1 →
      p ^ L p ∣ n + 1 ∧ (Nat.factorial (k + 1)).factorization p ≤ L p ∧
        ∀ i ≤ k, (i + 1).factorization p < L p) :
    small k n := by
  refine ⟨L, fun p hp hpk => ?_⟩
  obtain ⟨hdiv, hfac, hrows⟩ := hL p hp hpk
  refine ⟨hdiv, ?_⟩
  have hrows' (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
      (n - i).factorization p = (i + 1).factorization p := by
    have hi' := Finset.mem_range.mp hi
    have heq : n + 1 - (i + 1) = n - i := by omega
    rw [← heq]
    exact factorization_sub_of_saturation hp (by omega) (by omega) hdiv (hrows i (by omega))
  have hpos (i : ℕ) (hi : i ∈ Finset.range (k + 1)) : n - i ≠ 0 := by
    have := Finset.mem_range.mp hi
    omega
  have hdesc : (n.descFactorial (k + 1)).factorization p =
      (Nat.factorial (k + 1)).factorization p := by
    rw [Nat.descFactorial_eq_prod_range, Nat.factorial_eq_prod_range_add_one,
      Nat.factorization_prod_apply hpos, Nat.factorization_prod_apply (fun _ _ => Nat.succ_ne_zero _)]
    exact Finset.sum_congr rfl hrows'
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos hn).ne',
    Finsupp.add_apply] at hdesc
  exact hdesc.trans_le hfac

theorem small_of_large_powers {k n : ℕ} (hn : k + 1 ≤ n) (L : ℕ → ℕ)
    (hexp : ∀ p : ℕ, p.Prime → p ≤ k + 1 →
      p ^ L p ∣ n + 1 ∧ ¬ p ^ (L p + 1) ∣ (k + 1).factorial ∧ k + 1 < p ^ L p) :
    small k n := by
  apply small_of_saturation hn L
  intro p hp hpk
  obtain ⟨hdiv, hfac, hbound⟩ := hexp p hp hpk
  refine ⟨hdiv, ?_, fun i hi => ?_⟩
  · by_contra! h
    exact hfac ((hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mpr (by omega))
  · by_contra! h
    have hpdvd := (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero i)).mpr h
    have hple := Nat.le_of_dvd (by omega : 0 < i + 1) hpdvd
    omega

theorem middle_of_saturation {k n : ℕ} (hn : k + 1 ≤ n)
    (hA : ∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → p ∣ n + 1) :
    middle k n := by
  intro p hp hab hbc i hi
  suffices h : ¬ p ∣ n - i by
    rw [Nat.factorization_eq_zero_of_not_dvd h]
    exact Nat.zero_le _
  intro hdvd
  have heq : n + 1 - (n - i) = i + 1 := by omega
  have hle := Nat.le_of_dvd (by omega : 0 < i + 1) (heq ▸ Nat.dvd_sub (hA p hp hab hbc) hdvd)
  omega

/-- This one progression settles the small and middle conditions at every admissible width. -/
theorem local_from_factorial_square {k n : ℕ} (hk : 1 ≤ k) (hn : k + 1 ≤ n)
    (hA : ((2 * k).factorial)^2 ∣ n + 1) :
    small k n ∧ middle k n := by
  let F := (2 * k).factorial
  have hF0 : F ≠ 0 := Nat.factorial_ne_zero _
  constructor
  · apply small_of_saturation hn (fun p => 2 * F.factorization p)
    intro p hp hpk
    have hpF : p ∣ F := Nat.dvd_factorial hp.pos (by omega)
    have hFp := hp.factorization_pos_of_dvd hF0 hpF
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · rw [Nat.mul_comm 2, pow_mul]
      exact (pow_dvd_pow_of_dvd (Nat.ordProj_dvd F p) 2).trans hA
    · have hfac : (k + 1).factorial.factorization p ≤ F.factorization p :=
        Nat.factorization_le_factorization_of_dvd_right
          (a := p) (Nat.factorial_dvd_factorial (by omega : k + 1 ≤ 2 * k))
          (Nat.factorial_ne_zero _) hF0
      omega
    · have hiF : (i + 1).factorization p ≤ F.factorization p :=
        Nat.factorization_le_factorization_of_dvd_right
          (a := p) (Nat.dvd_factorial (show 0 < i + 1 by omega) (by omega : i + 1 ≤ 2 * k))
          (Nat.succ_ne_zero i) hF0
      omega
  · apply middle_of_saturation hn
    intro p hp _ hpk
    exact (Nat.dvd_factorial hp.pos hpk).trans ((dvd_pow_self F (by decide : 2 ≠ 0)).trans hA)

/-- Small-prime saturation at any width uses at least four factors of two. -/
theorem sixteen_dvd_add_one {k n : ℕ} (hk : 5 ≤ k) (hs : small k n) : 16 ∣ n + 1 := by
  obtain ⟨L, hL⟩ := hs
  obtain ⟨hdvd, hle⟩ := hL 2 Nat.prime_two (by omega)
  have hfac : 2 ^ 4 ∣ (6 : ℕ).factorial := by decide +kernel
  have hdvd' := hfac.trans (Nat.factorial_dvd_factorial (by omega : 6 ≤ k + 1))
  have hval := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp hdvd'
  exact (pow_dvd_pow 2 (show 4 ≤ L 2 by omega)).trans hdvd

#print axioms factorization_sub_of_saturation
#print axioms small_of_saturation
#print axioms middle_of_saturation
#print axioms local_from_factorial_square
#print axioms sixteen_dvd_add_one

end Erdos396Saturation
