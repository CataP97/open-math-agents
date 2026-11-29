import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact collinearity coordinates in three parallel or independent planes. -/

namespace Erdos101ThreePlanes

/-- A nonconstant height difference fixes the interpolation parameter,
including the cases in which the third point coincides with an endpoint. -/
theorem lifted_ratio_iff (a b c : Fin 2 → ℝ) (h₀ h₁ h₂ : ℝ) (h01 : h₀ ≠ h₁) :
    Collinear ℝ ({(a,h₀),(b,h₁),(c,h₂)} : Set ((Fin 2 → ℝ) × ℝ)) ↔
      c-a = ((h₂-h₀)/(h₁-h₀)) • (b-a) := by
  let p := (a,h₀)
  let q := (b,h₁)
  let s := (c,h₂)
  have hpq : p ≠ q := fun h => h01 (congrArg Prod.snd h)
  have hHeight : h₁-h₀ ≠ 0 := sub_ne_zero.mpr h01.symm
  change Collinear ℝ ({p,q,s} : Set ((Fin 2 → ℝ) × ℝ)) ↔ _
  constructor
  · intro h
    have hLine : s ∈ line[ℝ, p, q] :=
      h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hpq
    obtain ⟨r,hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hLine
    rw [AffineMap.lineMap_apply] at hr
    have hh := congrArg Prod.snd hr
    change r*(h₁-h₀)+h₀=h₂ at hh
    have hR : r = (h₂-h₀)/(h₁-h₀) := (eq_div_iff hHeight).mpr (by linarith)
    have hX := congrArg Prod.fst hr
    change r • (b-a)+a=c at hX
    rw [hR] at hX
    exact sub_eq_iff_eq_add.mpr hX.symm
  · intro h
    let r := (h₂-h₀)/(h₁-h₀)
    have hX : r • (b-a)+a=c := (sub_eq_iff_eq_add.mp h).symm
    have hh : r*(h₁-h₀)+h₀=h₂ := by
      change (h₂-h₀)/(h₁-h₀)*(h₁-h₀)+h₀=h₂
      rw [div_mul_cancel₀ _ hHeight]
      ring
    have hMap : AffineMap.lineMap p q r = s := by
      rw [AffineMap.lineMap_apply]
      exact Prod.ext hX hh
    have hLine : s ∈ line[ℝ, p, q] := mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨r,hMap⟩
    refine (collinear_insert_of_mem_affineSpan_pair hLine).subset ?_
    intro x hx
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc, or_comm, or_left_comm] using hx

theorem lifted_ratio_on_three_planes (a b c : Fin 2 → ℝ) (u v : ℝ)
    (h : c-a = (v/u) • (b-a)) (hu : u ≠ 0) (_hv : v ≠ 0) :
    Collinear ℝ ({(a,0),(b,u),(c,v)} : Set ((Fin 2 → ℝ) × ℝ)) :=
  (lifted_ratio_iff a b c 0 u v hu.symm).mpr (by simpa only [sub_zero] using h)

noncomputable def firstPoint (a u : ℝ) : Fin 4 → ℝ := ![0,a,1,u]
noncomputable def secondPoint (b v : ℝ) : Fin 4 → ℝ := ![b,0,1,v]
noncomputable def thirdPoint (c w : ℝ) : Fin 4 → ℝ := ![c,-1,0,w]

/-- After excluding the pairwise intersections of the planes, membership
of the third homogeneous point in the two-vector span is exactly the
product equation for two real affine transformations. -/
theorem projective_span_iff_affine_product {a b c u v w : ℝ} (ha : a ≠ 0) :
    thirdPoint c w ∈ Submodule.span ℝ ({firstPoint a u, secondPoint b v} : Set (Fin 4 → ℝ)) ↔
      b = a*c ∧ v = u+a*w := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨s,t,h⟩
    have h0 := congrFun h (0:Fin 4)
    have h1 := congrFun h (1:Fin 4)
    have h2 := congrFun h (2:Fin 4)
    have h3 := congrFun h (3:Fin 4)
    simp [firstPoint, secondPoint, thirdPoint] at h0 h1 h2 h3
    have hSa : a*s = -1 := by simpa only [mul_comm] using h1
    have hTa : a*t = 1 := by
      have hSum : a*(s+t)=0 := by rw [h2, mul_zero]
      rw [mul_add, hSa] at hSum
      linarith
    refine ⟨?_,?_⟩
    · calc
        b = (a*t)*b := by rw [hTa, one_mul]
        _ = a*c := by rw [mul_assoc,h0]
    · have hW : a*w = v-u := calc
        _ = a*(s*u+t*v) := by rw [h3]
        _ = (a*s)*u+(a*t)*v := by ring
        _ = _ := by rw [hSa,hTa]; ring
      linarith
  · rintro ⟨rfl,rfl⟩
    refine ⟨-a⁻¹,a⁻¹,?_⟩
    funext j
    fin_cases j <;>
      simp [firstPoint,secondPoint,thirdPoint,mul_add,← mul_assoc,inv_mul_cancel₀ ha]

#print axioms lifted_ratio_on_three_planes
#print axioms lifted_ratio_iff
#print axioms projective_span_iff_affine_product

end Erdos101ThreePlanes
