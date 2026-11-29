import Mathlib

/-! A rational gap forces growth of the denominator outside a small product. -/

namespace Erdos1052NonFermat

theorem combined_mass {K b w : ℚ} (hK : 1 ≤ K) (hw : 0 ≤ w)
    (boundB : b ≤ 1+1/K^2) (boundW : w ≤ 1+2/(K*(K+2))) :
    b*w ≤ 1+3/K^2 := by
  have pos : 0 < K := by linarith
  have sq : 0 < K^2 := by positivity
  have den : 0 < K*(K+2) := by positivity
  apply le_trans (mul_le_mul boundB boundW hw (by positivity))
  have product : (1+1/K^2)*(1+2/(K*(K+2))) =
      1+1/K^2+(2*(K^2+1))/(K^2*(K*(K+2))) := by
    field_simp
  rw [product]
  have small : (2*(K^2+1))/(K^2*(K*(K+2))) ≤ 2/K^2 := by
    apply (div_le_div_iff₀ (mul_pos sq den) sq).mpr
    have compare : K^2+1 ≤ K*(K+2) := by nlinarith
    have multiplied := mul_le_mul_of_nonneg_right compare (by positivity : 0 ≤ 2*K^2)
    nlinarith only [multiplied]
  calc
    _ ≤ 1+1/K^2+2/K^2 := add_le_add_right small _
    _ = _ := by rw [add_assoc, ←add_div]; norm_num

theorem denominator_gap {K A D : ℕ} {b w : ℚ} (key : 0 < K)
    (aPositive : 0 < A) (bPositive : 1 < b) (wPositive : 1 ≤ w)
    (bBound : b*w ≤ 1+3/(K:ℚ)^2) (balance : 2*(D:ℚ) = (A:ℚ)*b*w) :
    K^2 < 6*D := by
  have aPos : 0 < (A:ℚ) := by exact_mod_cast aPositive
  have kPos : 0 < (K:ℚ) := by exact_mod_cast key
  have keyPos : 0 < (K:ℚ)^2 := by positivity
  have mult : 1 < b*w := bPositive.trans_le (le_mul_of_one_le_right (by linarith) wPositive)
  have below : (A:ℚ) < 2*(D:ℚ) := by
    rw [balance, mul_assoc]
    simpa using mul_lt_mul_of_pos_left mult aPos
  have belowNat : A < 2*D := by exact_mod_cast below
  have oneGap : 1 ≤ 2*(D:ℚ) - (A:ℚ) := by
    have h : A+1 ≤ 2*D := by omega
    have hh : (A:ℚ)+1 ≤ 2*(D:ℚ) := by exact_mod_cast h
    linarith
  have up : (A:ℚ)*(b*w) ≤ (A:ℚ)*(1+3/(K:ℚ)^2) :=
    mul_le_mul_of_nonneg_left bBound aPos.le
  have up' : 2*(D:ℚ) ≤ (A:ℚ)+(3*(A:ℚ))/(K:ℚ)^2 := by
    rw [balance, mul_assoc]
    calc
      _ ≤ _ := up
      _ = _ := by ring
  have rem : (1:ℚ) ≤ (3*(A:ℚ))/(K:ℚ)^2 := by linarith
  have upper : (K:ℚ)^2 ≤ 3*(A:ℚ) := by
    simpa only [one_mul] using (le_div_iff₀ keyPos).mp rem
  exact_mod_cast (show (K:ℚ)^2 < 6*(D:ℚ) by linarith)

theorem binary_cutoff (s : ℕ) (hs : 1 ≤ s) : 2*(s+2) ≤ 3*2^s := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases h : s=0
    · subst s
      decide
    · have old := ih (by omega)
      rw [pow_succ]
      omega

end Erdos1052NonFermat

#print axioms Erdos1052NonFermat.combined_mass
#print axioms Erdos1052NonFermat.denominator_gap
#print axioms Erdos1052NonFermat.binary_cutoff
