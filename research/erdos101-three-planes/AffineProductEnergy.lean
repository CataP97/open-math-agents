import ThreePlaneCoordinates
import Mathlib.Combinatorics.Additive.Energy

/-! The chart as actual affine automorphisms, with the finite energy inequality. -/

namespace Erdos101ThreePlanes

open Finset

noncomputable def chart (a : ℝˣ) (u : ℝ) : ℝ ≃ᵃ[ℝ] ℝ :=
  AffineEquiv.constVAdd ℝ ℝ u * AffineEquiv.homothetyUnitsMulHom (0:ℝ) a

@[simp] theorem chart_apply (a : ℝˣ) (u x : ℝ) :
    chart a u x = u+(a:ℝ)*x := by
  simp [chart, AffineMap.homothety_def, smul_eq_mul]

theorem chart_product_iff (a b c : ℝˣ) (u v w : ℝ) :
    chart b v = chart a u*chart c w ↔ (b:ℝ)=(a:ℝ)*(c:ℝ) ∧ v=u+(a:ℝ)*w := by
  constructor
  · intro h
    have h0 := congrArg (fun f : ℝ ≃ᵃ[ℝ] ℝ => f 0) h
    have h1 := congrArg (fun f : ℝ ≃ᵃ[ℝ] ℝ => f 1) h
    simp [mul_add] at h0 h1
    exact ⟨by linarith only [h0,h1],h0⟩
  · rintro ⟨hb,hv⟩
    ext x
    simp [hb,hv,mul_add,mul_assoc,add_assoc]

theorem projective_span_iff_chart_product (a b c : ℝˣ) (u v w : ℝ) :
    thirdPoint (c:ℝ) w ∈ Submodule.span ℝ
      ({firstPoint (a:ℝ) u, secondPoint (b:ℝ) v} : Set (Fin 4 → ℝ)) ↔
      chart b v = chart a u*chart c w :=
  (projective_span_iff_affine_product a.ne_zero).trans (chart_product_iff a b c u v w).symm

/-- A union can be used for the energy in both the multiplicative and the
additive charts. This requires no commutativity of multiplication. -/
@[to_additive sum_solutions_energy_bound]
theorem product_solutions_energy_bound {G : Type*} [Mul G] [DecidableEq G]
    (A B C : Finset G) :
    ((A ×ˢ C).filter fun x => x.1*x.2 ∈ B).card^2 ≤
      B.card * Finset.mulEnergy (A∪C) (A∪C) :=
  (Finset.card_sq_le_card_mul_mulEnergy A C B).trans
    (Nat.mul_le_mul_left _ (Finset.mulEnergy_mono subset_union_left subset_union_right))

#print axioms projective_span_iff_chart_product
#print axioms product_solutions_energy_bound
#print axioms sum_solutions_energy_bound

end Erdos101ThreePlanes
