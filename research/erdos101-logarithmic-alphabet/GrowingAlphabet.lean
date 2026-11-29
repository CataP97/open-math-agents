import LogarithmicEntropy

/-! The power saving also allows a slowly growing alphabet. -/

namespace Erdos101FiniteAlphabet

open Real

private theorem exponent_estimates {r : ℝ} (low : 2 < r) (high : r ≤ 5/2) :
    8/5 ≤ tupleExponent r ∧ (4/5)*(r-2) ≤ 2-tupleExponent r := by
  have rp : 0 < r := by linarith
  unfold tupleExponent
  rw [← div_eq_mul_inv]
  refine ⟨(le_div_iff₀ rp).mpr (by linarith only [high]), ?_⟩
  have ratio : 2-4/r = 2*(r-2)/r := by
    field_simp [rp.ne']
    ring
  rw [ratio]
  apply (le_div_iff₀ rp).mpr
  have step := mul_le_mul_of_nonneg_right (show (4/5:ℝ)*r ≤ 2 by linarith only [high])
    (sub_nonneg.mpr low.le)
  nlinarith only [step]

theorem growing_alphabet_pointwise {B : ℕ} (positive : 1 ≤ B) {n : ℝ} (np : 0 < n)
    (large : 500 ≤ √(log n)) (cap : log (B : ℝ) ≤ √(log n)/500) :
    logarithmicLineConstant B * n^(logarithmicLineExponent B) ≤
      4*n^2*exp (-(√(log n))/200) := by
  let t := √(log n)
  let b := log (B : ℝ)
  let r := logarithmicCoefficient B
  let a := logarithmicLineExponent B
  have tl : 500 ≤ t := large
  have tp : 0 < t := by linarith only [tl]
  have bc : b ≤ t/500 := cap
  have bp : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have b1 : (1:ℝ) ≤ B := by exact_mod_cast positive
  have blog : 0 ≤ b := log_nonneg b1
  have logeq : log n = t^2 := (Real.sq_sqrt (sqrt_pos.mp tp).le).symm
  have M : rowLimit B = B^2 := max_eq_right (one_le_pow₀ positive)
  have logM : log (rowLimit B : ℝ) = 2*b := by
    rw [M, Nat.cast_pow, log_pow]
    norm_num [b]
  have den : 10000*(1+log (rowLimit B : ℝ)) ≤ 60*t := by
    rw [logM]
    linarith only [tl, bc]
  have dp : 0 < 10000*(1+log (rowLimit B : ℝ)) := by
    rw [logM]
    linarith only [blog]
  obtain ⟨rlo, rhi⟩ := logarithmicCoefficient_bounds B
  obtain ⟨alo, gap⟩ := exponent_estimates rlo rhi
  change 8/5 ≤ a at alo
  change (4/5)*(r-2) ≤ 2-a at gap
  have theta : 1/(60*t) ≤ r-2 := by
    change 1/(60*t) ≤ 2+1/(10000*(1+log (rowLimit B : ℝ)))-2
    rw [add_sub_cancel_left]
    apply (div_le_div_iff₀ (by positivity : 0 < 60*t) dp).mpr
    simpa only [one_mul] using den
  have gap_low : 1/(75*t) ≤ 2-a := calc
    _ = (4/5:ℝ)*(1/(60*t)) := by
      field_simp [tp.ne']
      ring
    _ ≤ (4/5:ℝ)*(r-2) := mul_le_mul_of_nonneg_left theta (by norm_num)
    _ ≤ 2-a := gap
  have rate : t/75 ≤ (2-a)*log n := calc
    _ = (1/(75*t))*log n := by
      rw [logeq]
      field_simp [tp.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right gap_low (sqrt_pos.mp tp).le
  have negative : 4*b-(2-a)*log n ≤ -t/200 := by linarith only [bc, rate, tp]
  have K : logarithmicLineConstant B ≤ 4*(B:ℝ)^4 := by
    change (((B^4 : ℕ) : ℝ)+1)/(a-1) ≤ 4*(B:ℝ)^4
    rw [Nat.cast_pow]
    apply (div_le_iff₀ (by linarith only [alo])).mpr
    have four : 1 ≤ (B:ℝ)^4 := one_le_pow₀ b1
    have low := mul_le_mul_of_nonneg_left (show (3/5:ℝ) ≤ a-1 by linarith only [alo])
      (show 0 ≤ 4*(B:ℝ)^4 by positivity)
    nlinarith only [low, four]
  change logarithmicLineConstant B * n^a ≤ 4*n^2*exp (-t/200)
  have power_B : (B:ℝ)^4 = exp (4*b) := by
    change (B:ℝ)^4 = exp (4*log (B:ℝ))
    rw [show (4:ℝ) = (4:ℕ) by norm_num, exp_nat_mul, exp_log bp]
  have power_N : n^2 = exp (2*log n) := by
    rw [show (2:ℝ) = (2:ℕ) by norm_num, exp_nat_mul, exp_log np]
  calc
    _ ≤ (4*(B:ℝ)^4)*n^a := mul_le_mul_of_nonneg_right K (rpow_nonneg np.le _)
    _ = 4*n^2*exp (4*b-(2-a)*log n) := by
      simp only [power_B, power_N, rpow_def_of_pos np, mul_assoc, ← exp_add]
      congr 1
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr negative) (by positivity)

#print axioms Erdos101FiniteAlphabet.growing_alphabet_pointwise

end Erdos101FiniteAlphabet
