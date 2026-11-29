import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! The standalone project-board lemma. -/

namespace Erdos101ThreePlanesStandalone

theorem lifted_ratio_on_three_planes (a b c : Fin 2 → ℝ) (u v : ℝ)
    (h : c-a = (v/u) • (b-a)) (hu : u ≠ 0) (_hv : v ≠ 0) :
    Collinear ℝ ({(a,0),(b,u),(c,v)} : Set ((Fin 2 → ℝ) × ℝ)) := by
  have hLine : (c,v) ∈ line[ℝ, (a,0), (b,u)] := by
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨v/u, ?_⟩
    rw [AffineMap.lineMap_apply]
    apply Prod.ext
    · change (v/u) • (b-a)+a=c
      rw [← h, sub_add_cancel]
    · change (v/u)*(u-0)+0=v
      simpa only [sub_zero, add_zero] using div_mul_cancel₀ v hu
  refine (collinear_insert_of_mem_affineSpan_pair hLine).subset ?_
  intro x hx
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc, or_comm, or_left_comm] using hx

#print axioms lifted_ratio_on_three_planes

end Erdos101ThreePlanesStandalone
