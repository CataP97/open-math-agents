import DigitConstraints
import BinaryEnvelope
import SmallOddWindows

/-! Exact least endpoints for the single-prime window comparisons. -/

namespace Erdos396PrimeEnvelope

def necessaryDigit (p k j : ℕ) : ℕ := max (carryFloor p j) (digit p k j)

def firstCandidate (p k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => firstCandidate p k j+p^j*necessaryDigit p k j

private theorem need_lt {p : ℕ} (p3 : 3 ≤ p) (k j : ℕ) : necessaryDigit p k j < p := by
  unfold necessaryDigit
  apply max_lt
  · unfold carryFloor
    split <;> omega
  · exact digit_lt (by omega) _ _

theorem first_candidate_lt {p : ℕ} (p3 : 3 ≤ p) (k m : ℕ) :
    firstCandidate p k m < p^m := by
  induction m with
  | zero => simp [firstCandidate]
  | succ j ih =>
    have prod := Nat.mul_le_mul_left (p^j) (Nat.succ_le_of_lt (need_lt p3 k j))
    rw [Nat.mul_succ] at prod
    simp only [firstCandidate,pow_succ]
    omega

private theorem candidate_prefix {p : ℕ} (p3 : 3 ≤ p) (k m i : ℕ) (im : i ≤ m) :
    firstCandidate p k m % p^i = firstCandidate p k i := by
  induction m with
  | zero =>
    have i0 : i = 0 := by omega
    subst i
    simp [firstCandidate]
  | succ j ih =>
    by_cases same : i = j+1
    · rw [same]
      exact Nat.mod_eq_of_lt (first_candidate_lt p3 k (j+1))
    have smaller : i ≤ j := by omega
    simp only [firstCandidate]
    have div : p^i ∣ p^j*necessaryDigit p k j :=
      (pow_dvd_pow p smaller).trans (dvd_mul_right _ _)
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd div,add_zero,Nat.mod_mod,ih smaller]

theorem candidate_digit {p : ℕ} (p3 : 3 ≤ p) (k m j : ℕ) (jm : j < m) :
    digit p (firstCandidate p k m) j = necessaryDigit p k j := by
  have a := candidate_prefix p3 k m j (by omega)
  have b := candidate_prefix p3 k m (j+1) (by omega)
  rw [residue_succ (by omega : 0 < p),a,firstCandidate] at b
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < p) _) (Nat.add_left_cancel b)

private theorem candidate_le_residue {p k n : ℕ} (hp : 0 < p) (m : ℕ)
    (h : ∀ j < m, necessaryDigit p k j ≤ digit p n j) :
    firstCandidate p k m ≤ n%p^m := by
  induction m with
  | zero => simp [firstCandidate]
  | succ j ih =>
    rw [firstCandidate,residue_succ hp]
    exact Nat.add_le_add (ih (fun i ij => h i (by omega)))
      (Nat.mul_le_mul_left _ (h j (Nat.lt_succ_self _)))

/-- If the factorial demand is m and the width fits into m digits, the
least paid endpoint has the coordinatewise least allowed digits. -/
theorem odd_first_window {p k m : ℕ} (prime : p.Prime) (odd : p ≠ 2)
    (demand : k.factorial.factorization p=m) (fits : k < p^m) :
    let t := firstCandidate p k m
    k ≤ t ∧ (t.descFactorial k).factorization p ≤ t.centralBinom.factorization p ∧
      ∀ n, k ≤ n → (n.descFactorial k).factorization p ≤ n.centralBinom.factorization p → t ≤ n := by
  let t := firstCandidate p k m
  have p3 : 3 ≤ p := by have := prime.two_le; omega
  have tlt : t < p^m := first_candidate_lt p3 k m
  have good (j : ℕ) (jm : j < m) : necessaryDigit p k j ≤ digit p t j := by
    rw [candidate_digit p3 k m j jm]
  have cf := (carries_iff_digits prime odd).mpr
    (fun j jm => (le_max_left _ _).trans (good j jm))
  have dom := (prefix_iff_digits prime.pos).mpr
    (fun j jm => (le_max_right _ _).trans (good j jm))
  have kn : k ≤ t := by
    by_cases m0 : m = 0
    · have k0 : k = 0 := by simpa [m0] using fits
      omega
    have h := dom m (Nat.pos_of_ne_zero m0) le_rfl
    rwa [Nat.mod_eq_of_lt fits,Nat.mod_eq_of_lt tlt] at h
  change k ≤ t ∧ _ ∧ _
  refine ⟨kn,(paid_at_factorial_threshold_iff prime tlt kn demand).mpr ⟨cf,dom⟩,?_⟩
  intro n nkn paid
  by_cases small : n < p^m
  · obtain ⟨c,d⟩ := (paid_at_factorial_threshold_iff prime small nkn demand).mp paid
    have digitC := (carries_iff_digits prime odd).mp c
    have digitD := (prefix_iff_digits prime.pos).mp d
    have low := candidate_le_residue prime.pos m
      (fun j jm => max_le (digitC j jm) (digitD j jm))
    rwa [Nat.mod_eq_of_lt small] at low
  · exact tlt.le.trans (le_of_not_gt small)

/-- The binary minimum is valid even for widths zero through three. -/
theorem binary_first_window (k : ℕ) :
    let t := max k (2^k.factorial.factorization 2-1)
    k ≤ t ∧ (t.descFactorial k).factorization 2 ≤ t.centralBinom.factorization 2 ∧
      ∀ n, k ≤ n → (n.descFactorial k).factorization 2 ≤ n.centralBinom.factorization 2 → t ≤ n := by
  let t := max k (2^k.factorial.factorization 2-1)
  refine ⟨le_max_left _ _,?_,?_⟩
  · change (t.descFactorial k).factorization 2 ≤ t.centralBinom.factorization 2
    by_cases wide : 4 ≤ k
    · have short := Erdos396BinaryEnvelope.binary_window_within_last_digits wide
      have less : k ≤ 2^k.factorial.factorization 2-1 := by omega
      unfold t
      rw [max_eq_right less,window_demand_at_last_digits Nat.prime_two short,
        central_at_last_digits Nat.prime_two]
    · have h : k ≤ 3 := by omega
      unfold t
      interval_cases k <;> decide +kernel
  · intro n kn enough
    exact max_le kn (Erdos396BinaryEnvelope.binary_least_endpoint
      ((factorial_window_lower kn).trans enough))

/-- The least endpoint that pays the demand of a length-k window at an odd prime. -/
def firstOddEndpoint (p k : ℕ) : ℕ :=
  if k < p then k
  else if k < 2*p then max k (p+(p+1)/2)
  else firstCandidate p k (k.factorial.factorization p)

theorem odd_first_window_all {p k : ℕ} (prime : p.Prime) (odd : p ≠ 2) :
    let t := firstOddEndpoint p k
    k ≤ t ∧ (t.descFactorial k).factorization p ≤ t.centralBinom.factorization p ∧
      ∀ n, k ≤ n → (n.descFactorial k).factorization p ≤ n.centralBinom.factorization p → t ≤ n := by
  by_cases short : k < p
  · simpa only [firstOddEndpoint,if_pos short] using
      (show k ≤ k ∧ (k.descFactorial k).factorization p ≤ k.centralBinom.factorization p ∧
        ∀ n, k ≤ n → (n.descFactorial k).factorization p ≤ n.centralBinom.factorization p → k ≤ n
        from ⟨le_rfl,first_odd_window_below_prime prime short,fun _ kn _ => kn⟩)
  · by_cases middle : k < 2*p
    · simpa only [firstOddEndpoint,if_neg short,if_pos middle] using
        first_odd_window_middle prime odd (le_of_not_gt short) middle
    · simpa only [firstOddEndpoint,if_neg short,if_neg middle] using
        odd_first_window prime odd rfl (wide_odd_window_fits prime odd (le_of_not_gt middle))

end Erdos396PrimeEnvelope

#print axioms Erdos396PrimeEnvelope.first_candidate_lt
#print axioms Erdos396PrimeEnvelope.candidate_digit
#print axioms Erdos396PrimeEnvelope.odd_first_window
#print axioms Erdos396PrimeEnvelope.binary_first_window
#print axioms Erdos396PrimeEnvelope.odd_first_window_all
