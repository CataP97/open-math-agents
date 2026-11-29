import Mathlib

/-! Exact optimization of the one-prime cost in the digit sieve. -/

namespace Erdos396DigitOptimal

def digitBase (p : ℕ) : ℕ := (p+1)/2

def digitCost (T p R : ℕ) : ℕ := (T/p^(R+1)+1)*digitBase p^R

def optimalDepth (T p : ℕ) : ℕ :=
  let k := Nat.log p T
  if digitCost T p (k-1) ≤ digitCost T p k then k-1 else k

def optimalCost (T p : ℕ) : ℕ := digitCost T p (optimalDepth T p)

theorem optimal_cost_formula (T p : ℕ) :
    optimalCost T p = min (digitCost T p (Nat.log p T-1)) (digitCost T p (Nat.log p T)) := by
  simp only [optimalCost,optimalDepth,min_def]
  split <;> rfl

private theorem digitBase_pos {p : ℕ} (hp : 2 ≤ p) : 0 < digitBase p := by
  unfold digitBase
  omega

private theorem step_decreases {T p R : ℕ} (hp : 2 ≤ p) (hT : p^(R+2) ≤ T) :
    digitCost T p (R+1) ≤ digitCost T p R := by
  let q := T/p^(R+1)
  let m := q/p
  let b := digitBase p
  have hDiv : m=T/p^(R+1+1) := by
    dsimp only [m,q]
    rw [Nat.div_div_eq_div_mul,pow_succ p (R+1)]
  have hpPow : 0<p^(R+1+1) := Nat.pow_pos (by omega)
  have hm : 1 ≤ m := by
    rw [hDiv,Nat.le_div_iff_mul_le hpPow,one_mul]
    exact hT
  have hQM : p*m ≤ q := by
    dsimp only [m]
    simpa only [Nat.mul_comm] using (Nat.div_mul_le_self q p)
  have hb2 : 2*b ≤ p+1 := by
    dsimp only [b,digitBase]
    simpa only [Nat.mul_comm] using Nat.div_mul_le_self (p+1) 2
  have hbP : b ≤ p := by omega
  let d := m-1
  have hmD : m=d+1 := by dsimp only [d]; omega
  have hHead : (m+1)*b ≤ q+1 := calc
    _ = d*b+2*b := by rw [hmD]; ring
    _ ≤ d*p+(p+1) := Nat.add_le_add (Nat.mul_le_mul_left d hbP) hb2
    _ = p*m+1 := by rw [hmD]; ring
    _ ≤ _ := Nat.add_le_add_right hQM 1
  change (T/p^(R+1+1)+1)*b^(R+1) ≤ (q+1)*b^R
  rw [←hDiv,pow_succ]
  calc
    _ = ((m+1)*b)*b^R := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hHead

private theorem decreases_before {T p k u v : ℕ} (hp : 2 ≤ p) (hT : p^k ≤ T)
    (huv : u ≤ v) (hv : v<k) : digitCost T p v ≤ digitCost T p u := by
  induction v, huv using Nat.le_induction with
  | base => rfl
  | succ v huv ih =>
    have hp0 : 0<p := by omega
    have hd : v+2 ≤ k := by omega
    exact (step_decreases hp ((Nat.pow_le_pow_right hp0 hd).trans hT)).trans (ih (by omega))

private theorem increases_after {T p k r : ℕ} (hp : 2 ≤ p) (hT : T<p^(k+1)) (hkr : k ≤ r) :
    digitCost T p k ≤ digitCost T p r := by
  have hp0 : 0<p := by omega
  have hR : T < p^(r+1) := hT.trans_le (Nat.pow_le_pow_right hp0 (by omega))
  unfold digitCost
  rw [Nat.div_eq_of_lt hT,Nat.div_eq_of_lt hR,zero_add,one_mul,one_mul]
  exact Nat.pow_le_pow_right (digitBase_pos hp) hkr

/-- The exact cost is minimized at one of two consecutive depths. The
cut lies between depths where a complete residue block still fits and
depths where the floor quotient has become zero. -/
theorem optimal_cost_le_cost {T p : ℕ} (hp : 2 ≤ p) (R : ℕ) :
    optimalCost T p ≤ digitCost T p R := by
  rcases eq_or_ne T 0 with rfl | hT
  · rw [optimal_cost_formula]
    have hPow := Nat.pow_le_pow_right (digitBase_pos hp) (Nat.zero_le R)
    simpa [digitCost] using hPow
  let k := Nat.log p T
  rw [optimal_cost_formula]
  by_cases hR : R<k
  · have hk : k-1<k := by omega
    exact (min_le_left _ _).trans
      (decreases_before hp (Nat.pow_log_le_self p hT) (by omega) hk)
  · exact (min_le_right _ _).trans
      (increases_after hp (Nat.lt_pow_succ_log_self (by omega) T) (by omega))

private theorem cost_ge_base {T p R : ℕ} (hp : 2 ≤ p) (hR : 1 ≤ R) :
    digitBase p ≤ digitCost T p R := by
  have hP : digitBase p ≤ digitBase p^R := by
    simpa only [pow_one] using Nat.pow_le_pow_right (digitBase_pos hp) hR
  exact hP.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos (T/p^(R+1))))

/-- Once the prime square exceeds the range, the two possible costs
are exactly the cost with no extra digit and the size of one digit box. -/
theorem optimal_cost_above_sqrt {T p : ℕ} (hp : 2 ≤ p) (hT : T<p^2) :
    optimalCost T p = min (T/p+1) (digitBase p) := by
  apply le_antisymm
  · refine le_min ?_ ?_
    · simpa [digitCost] using (optimal_cost_le_cost (T:=T) hp 0)
    · simpa [digitCost,Nat.div_eq_of_lt hT] using (optimal_cost_le_cost (T:=T) hp 1)
  · by_cases hZero : optimalDepth T p=0
    · unfold optimalCost
      rw [hZero]
      simp [digitCost]
    · exact (min_le_right _ _).trans (cost_ge_base hp (Nat.pos_of_ne_zero hZero))

/-- For odd primes with p squared above twice the range, a digit box
cannot improve the unrefined residue cost. -/
theorem no_saving_above_sqrt_twice {T p : ℕ} (hp : p.Prime) (hp2 : p≠2) (hT : 2*T<p^2) :
    optimalCost T p = T/p+1 := by
  obtain ⟨e,he⟩ := hp.odd_of_ne_two hp2
  have hB : 2*digitBase p=p+1 := by unfold digitBase; omega
  have hEq : 2*(p*digitBase p)=p*(p+1) := by rw [mul_left_comm 2 p,hB]
  have hSq : p^2 ≤ p*(p+1) := by rw [pow_two]; exact Nat.mul_le_mul_left p (Nat.le_succ _)
  have hDiv : T/p<digitBase p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by
    rw [Nat.mul_comm]
    omega)
  rw [optimal_cost_above_sqrt hp.two_le (by omega),min_eq_left (by omega)]

private theorem adjacent_cost_comparison {T p k : ℕ} (hp : 2 ≤ p) (hT : T<p^(k+1)) :
    digitCost T p (k-1) ≤ 2*digitCost T p k := by
  cases k with
  | zero => simp only [Nat.zero_sub]; omega
  | succ j =>
    let b := digitBase p
    have hpPow : 0<p^(j+1) := Nat.pow_pos (by omega)
    have hq : T/p^(j+1)<p := (Nat.div_lt_iff_lt_mul hpPow).mpr (by
      simpa only [pow_succ p (j+1),Nat.mul_comm] using hT)
    have hb : p ≤ 2*b := by dsimp only [b,digitBase]; omega
    have hqB : T/p^(j+1)+1 ≤ 2*b := by omega
    change (T/p^(j+1)+1)*b^j ≤ 2*((T/p^(j+1+1)+1)*b^(j+1))
    rw [Nat.div_eq_of_lt hT,zero_add,one_mul,pow_succ]
    exact (Nat.mul_le_mul_right _ hqB).trans_eq (by ring)

/-- The usual last-complete-block choice loses at most a factor of two. -/
theorem complete_block_cost_le_twice_optimal {T p : ℕ} (hp : 2 ≤ p) :
    digitCost T p (Nat.log p T-1) ≤ 2*optimalCost T p := by
  let k := Nat.log p T
  rw [optimal_cost_formula]
  change digitCost T p (k-1) ≤ 2*min (digitCost T p (k-1)) (digitCost T p k)
  by_cases h : digitCost T p (k-1) ≤ digitCost T p k
  · rw [min_eq_left h]; omega
  · rw [min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))]
    exact adjacent_cost_comparison hp (Nat.lt_pow_succ_log_self (by omega) T)

#print axioms optimal_cost_formula
#print axioms step_decreases
#print axioms optimal_cost_le_cost
#print axioms optimal_cost_above_sqrt
#print axioms no_saving_above_sqrt_twice
#print axioms complete_block_cost_le_twice_optimal

end Erdos396DigitOptimal
