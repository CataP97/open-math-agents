import DeletionBound
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Ring

/-! Dense retained subsets transfer subquadratic four-point-line bounds. -/
open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos101Deletion

open Filter Asymptotics

theorem little_o_by_dense_subsets (S : ℕ → Finset ℝ²) (size : ∀ n, (S n).card≤n)
    (approximate : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∃ C ⊆ S n, ((S n\C).card : ℝ) ≤ ε*(n : ℝ) ∧
        ((linesWithPointsFor 4 (C : Set ℝ²)).ncard : ℝ) ≤ ε*(n : ℝ)^2) :
    (fun n => ((linesWithPointsFor 4 (S n : Set ℝ²)).ncard : ℝ)) =o[atTop]
      (fun n => (n : ℝ)^2) := by
  rw [isLittleO_iff]
  intro ε positive
  filter_upwards [approximate (ε/2) (half_pos positive)] with n available
  obtain ⟨C,sub,close,small⟩ := available
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (sq_nonneg _)]
  have deleted := deletion_bound sub
  have realBound : ((linesWithPointsFor 4 (S n : Set ℝ²)).ncard : ℝ) ≤
      ((linesWithPointsFor 4 (C : Set ℝ²)).ncard : ℝ) +
        ((S n\C).card : ℝ)*((((S n).card-1)/3 : ℕ) : ℝ) := by exact_mod_cast deleted
  have divCap : ((S n).card-1)/3≤n :=
    (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans (size n))
  have divReal : ((((S n).card-1)/3 : ℕ) : ℝ)≤(n : ℝ) := by exact_mod_cast divCap
  have cost := mul_le_mul_of_nonneg_left divReal (Nat.cast_nonneg ((S n\C).card) : (0:ℝ)≤_)
  have scaled := mul_le_mul_of_nonneg_right close (Nat.cast_nonneg n : (0:ℝ)≤_)
  calc
    _ ≤ ((linesWithPointsFor 4 (C : Set ℝ²)).ncard : ℝ) +
        ((S n\C).card : ℝ)*((((S n).card-1)/3 : ℕ) : ℝ) := realBound
    _ ≤ (ε/2)*(n : ℝ)^2+((ε/2)*(n : ℝ))*(n : ℝ) := add_le_add small (cost.trans scaled)
    _ = ε*(n : ℝ)^2 := by ring

end Erdos101Deletion

#print axioms Erdos101Deletion.little_o_by_dense_subsets
