import Mathlib

/-! Pair projections and the missing rectangle for finite affine rows. -/
namespace Erdos101FiniteAlphabet

open Finset

def AffineRow (t x : Fin 4 → ℝ) : Prop :=
  ∃ a b : ℝ, ∀ i, x i = a + b * t i

theorem affine_row_pair_injective {t x y : Fin 4 → ℝ} (distinct : Function.Injective t)
    (hx : AffineRow t x) (hy : AffineRow t y) {i j : Fin 4} (ij : i ≠ j)
    (hi : x i = y i) (hj : x j = y j) : x = y := by
  obtain ⟨a, b, ex⟩ := hx
  obtain ⟨c, d, ey⟩ := hy
  rw [ex i, ey i] at hi
  rw [ex j, ey j] at hj
  have zero : (b - d) * (t i - t j) = 0 := by linear_combination hi - hj
  have bd : b = d := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right
    (sub_ne_zero.mpr (fun eq => ij (distinct eq))))
  have ac : a = c := by rw [bd] at hi; linarith only [hi]
  ext k
  rw [ex, ey, ac, bd]

noncomputable def values (R : Finset (Fin 4 → ℝ)) (i : Fin 4) : Finset ℝ := by
  classical
  exact R.image (fun r => r i)

theorem mem_values {R : Finset (Fin 4 → ℝ)} {r : Fin 4 → ℝ}
    (member : r ∈ R) (i : Fin 4) : r i ∈ values R i := by
  classical
  exact Finset.mem_image_of_mem _ member

def Rectangular (R : Finset (Fin 4 → ℝ)) (i j : Fin 4) : Prop :=
  ∀ a ∈ values R i, ∀ b ∈ values R j, ∃ r ∈ R, r i = a ∧ r j = b

/-- The three pair projections of the left, interior and right positions
cannot all contain their full Cartesian products. -/
theorem affine_rows_not_rectangular {R : Finset (Fin 4 → ℝ)} {t : Fin 4 → ℝ}
    (injective : Function.Injective t) (left : t 0 < t 1) (right : t 1 < t 3)
    (rows : ∀ r ∈ R, AffineRow t r) (many : 1 < R.card) :
    ¬ (Rectangular R 0 3 ∧ Rectangular R 0 1 ∧ Rectangular R 1 3) := by
  classical
  rintro ⟨reach03, reach01, reach13⟩
  have rn : R.Nonempty := Finset.card_pos.mp (by omega)
  have vn (i : Fin 4) : (values R i).Nonempty := by
    obtain ⟨r, rm⟩ := rn
    exact ⟨r i, mem_values rm i⟩
  let a := (values R 0).min' (vn 0)
  let b := (values R 3).min' (vn 3)
  have am : a ∈ values R 0 := Finset.min'_mem _ _
  have bm : b ∈ values R 3 := Finset.min'_mem _ _
  obtain ⟨r, rm, r0, r3⟩ := reach03 a am b bm
  let w := (t 3 - t 1) / (t 3 - t 0)
  let v := (t 1 - t 0) / (t 3 - t 0)
  have den : 0 < t 3 - t 0 := sub_pos.mpr (left.trans right)
  have wp : 0 < w := div_pos (sub_pos.mpr right) den
  have vp : 0 < v := div_pos (sub_pos.mpr left) den
  have interpolate (x : Fin 4 → ℝ) (xm : x ∈ R) :
      x 1 = w * x 0 + v * x 3 := by
    obtain ⟨c, d, eq⟩ := rows x xm
    rw [eq 1, eq 0, eq 3]
    dsimp [w, v]
    field_simp [den.ne']
    ring
  have base0 {s : Fin 4 → ℝ} (sm : s ∈ R) : r 0 ≤ s 0 := by
    rw [r0]
    exact Finset.min'_le _ _ (mem_values sm 0)
  have base3 {s : Fin 4 → ℝ} (sm : s ∈ R) : r 3 ≤ s 3 := by
    rw [r3]
    exact Finset.min'_le _ _ (mem_values sm 3)
  have equal (s : Fin 4 → ℝ) (sm : s ∈ R) : s = r := by
    have eq0 : s 0 = r 0 := by
      by_contra diff
      have large := lt_of_le_of_ne (base0 sm) (fun eq => diff eq.symm)
      obtain ⟨u, um, u0, u1⟩ :=
        reach01 (s 0) (mem_values sm 0) (r 1) (mem_values rm 1)
      have compare := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left large wp)
        (mul_le_mul_of_nonneg_left (base3 um) vp.le)
      rw [← u0, ← interpolate r rm, ← interpolate u um, u1] at compare
      exact (lt_irrefl _) compare
    have eq3 : s 3 = r 3 := by
      by_contra diff
      have large := lt_of_le_of_ne (base3 sm) (fun eq => diff eq.symm)
      obtain ⟨u, um, u1, u3⟩ :=
        reach13 (r 1) (mem_values rm 1) (s 3) (mem_values sm 3)
      have compare := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (base0 um) wp.le)
        (mul_lt_mul_of_pos_left large vp)
      rw [← u3, ← interpolate r rm, ← interpolate u um, u1] at compare
      exact (lt_irrefl _) compare
    exact affine_row_pair_injective injective (rows s sm) (rows r rm) (by decide) eq0 eq3
  have cap : R.card ≤ 1 := by
    rw [← Finset.card_singleton r]
    exact Finset.card_le_card (fun s sm => Finset.mem_singleton.mpr (equal s sm))
  omega

end Erdos101FiniteAlphabet

#print axioms Erdos101FiniteAlphabet.affine_row_pair_injective
#print axioms Erdos101FiniteAlphabet.affine_rows_not_rectangular
