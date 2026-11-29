import AffineRows
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A comparison identity for affine rows on three ordered marks. -/

namespace Erdos101SignEntropy

open Erdos101FiniteAlphabet

noncomputable def cmpSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

@[simp] theorem cmp_zero : cmpSign 0 = 0 := by simp [cmpSign]

theorem cmp_pos {x : ℝ} (h : 0 < x) : cmpSign x = 1 := by simp [cmpSign, h]

theorem cmp_neg {x : ℝ} (h : x < 0) : cmpSign x = -1 := by
  simp [cmpSign, h, (not_lt_of_ge h.le)]

theorem cmp_negate (x : ℝ) : cmpSign (-x) = -cmpSign x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [cmp_pos (neg_pos.mpr h), cmp_neg h]
    norm_num
  · simp
  · rw [cmp_neg (neg_neg_of_pos h), cmp_pos h]

theorem cmp_abs (x : ℝ) : |cmpSign x| ≤ 1 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · norm_num [cmp_neg h]
  · norm_num
  · norm_num [cmp_pos h]

theorem cmp_positive_scale {c : ℝ} (h : 0 < c) (x : ℝ) :
    cmpSign (c*x) = cmpSign x := by
  rcases lt_trichotomy x 0 with hn | rfl | hp
  · rw [cmp_neg (mul_neg_of_pos_of_neg h hn), cmp_neg hn]
  · simp
  · rw [cmp_pos (mul_pos h hp), cmp_pos hp]

private theorem sign_of_sum (x z : ℝ) :
    cmpSign x * cmpSign (x+z) + cmpSign (x+z) * cmpSign z - cmpSign x * cmpSign z =
      if x = 0 ∧ z = 0 then 0 else 1 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;>
    rcases lt_trichotomy z 0 with hz | rfl | hz
  · norm_num [cmp_neg hx, cmp_neg hz, cmp_neg (add_neg hx hz), hx.ne]
  · norm_num [cmp_neg hx, hx.ne]
  · simp only [cmp_neg hx, cmp_pos hz, if_neg (show ¬(x=0 ∧ z=0) from fun h => hx.ne h.1)]
    ring
  · norm_num [cmp_neg hz, hz.ne]
  · simp
  · norm_num [cmp_pos hz, hz.ne']
  · simp only [cmp_pos hx, cmp_neg hz, if_neg (show ¬(x=0 ∧ z=0) from fun h => hx.ne' h.1)]
    ring
  · norm_num [cmp_pos hx, hx.ne']
  · norm_num [cmp_pos hx, cmp_pos hz, cmp_pos (add_pos hx hz), hx.ne']

theorem weighted_sign_identity {x y z a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (between : b*y = a*x+c*z) :
    cmpSign x * cmpSign y + cmpSign y * cmpSign z - cmpSign x * cmpSign z =
      if x = 0 ∧ z = 0 then 0 else 1 := by
  have h := sign_of_sum (a*x) (c*z)
  rw [← between, cmp_positive_scale ha, cmp_positive_scale hb, cmp_positive_scale hc] at h
  simpa only [mul_eq_zero, ha.ne', hc.ne', false_or] using h

theorem affine_comparison_identity {t x y : Fin 4 → ℝ} (inj : Function.Injective t)
    {i j k : Fin 4} (hij : t i < t j) (hjk : t j < t k)
    (hx : AffineRow t x) (hy : AffineRow t y) :
    cmpSign (x i-y i) * cmpSign (x j-y j) + cmpSign (x j-y j) * cmpSign (x k-y k) -
      cmpSign (x i-y i) * cmpSign (x k-y k) = if x = y then 0 else 1 := by
  have hik := hij.trans hjk
  have relation : (t k-t i)*(x j-y j) =
      (t k-t j)*(x i-y i) + (t j-t i)*(x k-y k) := by
    obtain ⟨ax, bx, xeq⟩ := hx
    obtain ⟨ay, by_, yeq⟩ := hy
    simp only [xeq, yeq]
    ring
  have equal : (x i-y i = 0 ∧ x k-y k = 0) ↔ x = y := by
    refine ⟨fun h => affine_row_pair_injective inj hx hy (fun h' => hik.ne (congrArg t h'))
      (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2), ?_⟩
    rintro rfl
    simp
  simpa only [equal] using
    weighted_sign_identity (sub_pos.mpr hjk) (sub_pos.mpr hik) (sub_pos.mpr hij) relation

theorem ordered_three {t : Fin 4 → ℝ} (injective : Function.Injective t) :
    ∃ i j k : Fin 4, t i < t j ∧ t j < t k := by
  have n01 : t 0 ≠ t 1 := fun h => (by decide : (0 : Fin 4) ≠ 1) (injective h)
  have n02 : t 0 ≠ t 2 := fun h => (by decide : (0 : Fin 4) ≠ 2) (injective h)
  have n12 : t 1 ≠ t 2 := fun h => (by decide : (1 : Fin 4) ≠ 2) (injective h)
  rcases lt_or_gt_of_ne n01 with a | a
  · rcases lt_or_gt_of_ne n12 with b | b
    · exact ⟨0, 1, 2, a, b⟩
    · rcases lt_or_gt_of_ne n02 with c | c
      · exact ⟨0, 2, 1, c, b⟩
      · exact ⟨2, 0, 1, c, a⟩
  · rcases lt_or_gt_of_ne n02 with b | b
    · exact ⟨1, 0, 2, a, b⟩
    · rcases lt_or_gt_of_ne n12 with c | c
      · exact ⟨1, 2, 0, c, b⟩
      · exact ⟨2, 1, 0, c, a⟩

#print axioms Erdos101SignEntropy.cmp_negate
#print axioms Erdos101SignEntropy.cmp_abs
#print axioms Erdos101SignEntropy.weighted_sign_identity
#print axioms Erdos101SignEntropy.affine_comparison_identity
#print axioms Erdos101SignEntropy.ordered_three

end Erdos101SignEntropy
