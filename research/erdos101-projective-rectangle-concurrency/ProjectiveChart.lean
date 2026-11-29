import Mathlib

/-! Affine chart changes rescale barycentric gains by vertex factors. -/

namespace Erdos101ProjectiveRectangles

theorem rescale_preserves_balance {X Y : Type*} (G : X → Y → ℝ)
    (r : X → ℝ) (s : Y → ℝ) {x₁ x₂ : X} {y₁ y₂ : Y}
    (hr₁ : r x₁≠0) (hr₂ : r x₂≠0) (hs₁ : s y₁≠0) (hs₂ : s y₂≠0) :
    ((r x₁/s y₁)*G x₁ y₁)*((r x₂/s y₂)*G x₂ y₂) =
      ((r x₁/s y₂)*G x₁ y₂)*((r x₂/s y₁)*G x₂ y₁) ↔
      G x₁ y₁*G x₂ y₂=G x₁ y₂*G x₂ y₁ := by
  let k := (r x₁*r x₂)/(s y₁*s y₂)
  have hk : k≠0 := div_ne_zero (mul_ne_zero hr₁ hr₂) (mul_ne_zero hs₁ hs₂)
  have h₁ : ((r x₁/s y₁)*G x₁ y₁)*((r x₂/s y₂)*G x₂ y₂) =
      k*(G x₁ y₁*G x₂ y₂) := by
    dsimp [k]
    field_simp [hs₁,hs₂]
  have h₂ : ((r x₁/s y₂)*G x₁ y₂)*((r x₂/s y₁)*G x₂ y₁) =
      k*(G x₁ y₂*G x₂ y₁) := by
    dsimp [k]
    field_simp [hs₁,hs₂]
  rw [h₁,h₂]
  constructor
  · exact mul_left_cancel₀ hk
  · intro h
    rw [h]

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

private theorem affine_map_barycentric (F : V →ᵃ[ℝ] W) {x y z : V} {a b : ℝ}
    (hab : a+b=1) (hxyz : z=a•x+b•y) : F z=a•F x+b•F y := by
  have ha : 1-b=a := by linarith
  have hline : z=AffineMap.lineMap x y b := by
    rw [AffineMap.lineMap_apply_module,ha]
    exact hxyz
  rw [hline, F.apply_lineMap, AffineMap.lineMap_apply_module,ha]

theorem projective_chart_coefficients (F : V →ᵃ[ℝ] W) (s : V →ᵃ[ℝ] ℝ)
    {x y z : V} (hx : s x≠0) (hy : s y≠0) (hz : s z≠0)
    {a b : ℝ} (hab : a+b=1) (hxyz : z=a•x+b•y) :
    a*s x/s z + b*s y/s z=1 ∧
    (s z)⁻¹•F z=(a*s x/s z)•((s x)⁻¹•F x)+(b*s y/s z)•((s y)⁻¹•F y) := by
  have hs : s z=a*s x+b*s y := by
    simpa only [smul_eq_mul] using affine_map_barycentric s hab hxyz
  have hF := affine_map_barycentric F hab hxyz
  refine ⟨by rw [←add_div,←hs,div_self hz],?_⟩
  have h₁ : (a*s x/s z)•((s x)⁻¹•F x)=(s z)⁻¹•(a•F x) := by
    simp only [smul_smul]
    have h : (a*s x/s z)*(s x)⁻¹=(s z)⁻¹*a := by field_simp [hx,hz]
    rw [h]
  have h₂ : (b*s y/s z)•((s y)⁻¹•F y)=(s z)⁻¹•(b•F y) := by
    simp only [smul_smul]
    have h : (b*s y/s z)*(s y)⁻¹=(s z)⁻¹*b := by field_simp [hy,hz]
    rw [h]
  rw [h₁,h₂,←smul_add,←hF]

theorem transformed_odds {a b sx sy sz : ℝ} (ha : a≠0) (hx : sx≠0) (hz : sz≠0) :
    (b*sy/sz)/(a*sx/sz) = (sy/sx)*(b/a) := by
  field_simp [ha,hx,hz]

#print axioms rescale_preserves_balance
#print axioms projective_chart_coefficients
#print axioms transformed_odds

end Erdos101ProjectiveRectangles
