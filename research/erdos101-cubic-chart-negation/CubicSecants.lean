import FormalConjecturesUtil
import Mathlib.Tactic.Ring

/-! The three roots of a secant of the cubic graph. -/

namespace Erdos101CubicChart

open EuclideanGeometry

noncomputable def cubicPoint (x : ℝ) : ℝ² := !₂[x,x^3]

@[simp] theorem cubicPoint_zero (x : ℝ) : cubicPoint x 0=x := rfl
@[simp] theorem cubicPoint_one (x : ℝ) : cubicPoint x 1=x^3 := rfl

theorem cubicPoint_injective : Function.Injective cubicPoint := by
  intro x y h
  exact congrArg (fun p : ℝ² => p 0) h

/-- The third possible graph point on a secant has parameter minus the
sum of the first two, including when two of the possible roots coincide. -/
theorem cubic_secant_iff {x y z : ℝ} (hxy : x ≠ y) :
    cubicPoint z ∈ line[ℝ,cubicPoint x,cubicPoint y] ↔ x=z ∨ y=z ∨ -(x+y)=z := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
    rw [AffineMap.lineMap_apply_module'] at ht
    have hX := congrArg (fun p : ℝ² => p 0) ht
    have hY := congrArg (fun p : ℝ² => p 1) ht
    simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,
      cubicPoint_zero,cubicPoint_one] at hX hY
    have hProduct : (y-x)*((z-x)*(z-y)*(z+x+y))=0 := by
      linear_combination (y^3-x^3)*hX-(y-x)*hY
    have hRoots := (mul_eq_zero.mp hProduct).resolve_left (sub_ne_zero.mpr hxy.symm)
    rcases mul_eq_zero.mp hRoots with hEither | hThird
    · rcases mul_eq_zero.mp hEither with hFirst | hSecond
      · exact Or.inl (sub_eq_zero.mp hFirst).symm
      · exact Or.inr (Or.inl (sub_eq_zero.mp hSecond).symm)
    · exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | rfl)
    · exact left_mem_affineSpan_pair ℝ _ _
    · exact right_mem_affineSpan_pair ℝ _ _
    · apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
      refine ⟨(-(x+y)-x)/(y-x),?_⟩
      rw [AffineMap.lineMap_apply_module']
      ext i
      fin_cases i
      · change (-(x+y)-x)/(y-x)*(y-x)+x=-(x+y)
        field_simp [sub_ne_zero.mpr hxy.symm]
        ring
      · change (-(x+y)-x)/(y-x)*(y^3-x^3)+x^3=(-(x+y))^3
        field_simp [sub_ne_zero.mpr hxy.symm]
        ring

theorem cubic_triple_collinear {x y : ℝ} (hxy : x ≠ y) :
    Collinear ℝ ({cubicPoint x,cubicPoint y,cubicPoint (-(x+y))} : Set ℝ²) := by
  have hLine := (cubic_secant_iff hxy).mpr (Or.inr (Or.inr rfl))
  have hCol := collinear_insert_of_mem_affineSpan_pair hLine
  convert hCol using 1
  ext p
  simp [or_comm,or_left_comm]

/-- A secant through two positive graph parameters determines their ordered pair. -/
theorem cubic_positive_secants_injective {x y u v : ℝ}
    (hx : 0 < x) (hxy : x < y) (hu : 0 < u) (huv : u < v)
    (hLine : line[ℝ,cubicPoint x,cubicPoint y] = line[ℝ,cubicPoint u,cubicPoint v]) :
    x=u ∧ y=v := by
  have hU : cubicPoint u ∈ line[ℝ,cubicPoint x,cubicPoint y] := by
    rw [hLine]
    exact left_mem_affineSpan_pair ℝ _ _
  have hV : cubicPoint v ∈ line[ℝ,cubicPoint x,cubicPoint y] := by
    rw [hLine]
    exact right_mem_affineSpan_pair ℝ _ _
  rcases (cubic_secant_iff hxy.ne).mp hU with h1 | h1 | h1 <;>
    rcases (cubic_secant_iff hxy.ne).mp hV with h2 | h2 | h2 <;>
    constructor <;> linarith

#print axioms cubic_secant_iff
#print axioms cubic_positive_secants_injective

end Erdos101CubicChart
