import Erdos101AnchorCodes
import Mathlib.Tactic.Ring

/-! With five noncollinear anchors fixed, a Pascal identity in the
sixth anchor imposes a nonzero conic equation. -/

namespace Erdos101GenericAnchors

/-- Homogeneous determinant of the three opposite-side intersections. -/
def pascalDeterminant {K : Type*} [CommRing K] (a b c d e f : Homogeneous K) : K :=
  determinant (meet a b d e) (meet b c e f) (meet c d f a)

private def scaled {K : Type*} [CommRing K] (s : K) (x : Homogeneous K) : Homogeneous K :=
  (s*x.1,s*x.2.1,s*x.2.2)

private theorem scale_scale {K : Type*} [CommRing K] (s t : K) (x : Homogeneous K) :
    scaled s (scaled t x) = scaled (s*t) x := by
  simp [scaled,mul_assoc]

private theorem cross_scale_right {K : Type*} [CommRing K] (x y : Homogeneous K) (s : K) :
    cross x (scaled s y) = scaled s (cross x y) := by
  apply Prod.ext
  · simp [cross,scaled]
    ring
  · apply Prod.ext <;> simp [cross,scaled] <;> ring

private theorem determinant_scale_second_third {K : Type*} [CommRing K]
    (x y z : Homogeneous K) (s t : K) :
    determinant x (scaled s y) (scaled t z) = (s*t)*determinant x y z := by
  simp [determinant,cross,scaled]
  ring

private theorem pascal_join_left {K : Type*} [CommRing K] (e c a d : Homogeneous K) :
    cross e (meet e c a d) = scaled (determinant e a d) (cross e c) := by
  apply Prod.ext
  · simp [cross,meet,scaled,determinant]
    ring
  · apply Prod.ext <;> simp [cross,meet,scaled,determinant] <;> ring

private theorem pascal_join_right {K : Type*} [CommRing K] (e c a d : Homogeneous K) :
    cross (meet e c a d) a = scaled (determinant a e c) (cross a d) := by
  apply Prod.ext
  · simp [cross,meet,scaled,determinant]
    ring
  · apply Prod.ext <;> simp [cross,meet,scaled,determinant] <;> ring

private theorem cross_sharing_endpoint {K : Type*} [CommRing K] (a b c : Homogeneous K) :
    cross (cross a c) (cross b c) = scaled (determinant c a b) c := by
  apply Prod.ext
  · simp [cross,scaled,determinant]
    ring
  · apply Prod.ext <;> simp [cross,scaled,determinant] <;> ring

private theorem determinant_meet_endpoint {K : Type*} [CommRing K]
    (a b c d e : Homogeneous K) :
    determinant (meet a b d e) c d = -(determinant a b d * determinant e c d) := by
  simp [cross,meet,determinant]
  ring

private theorem pascal_det_at_side_intersection {K : Type*} [CommRing K]
    (a b c d e : Homogeneous K) :
    pascalDeterminant a b c d e (meet e c a d) =
      ((determinant e a d * determinant c b e) *
        (determinant a e c * determinant d c a)) *
        -(determinant a b d * determinant e c d) := by
  change determinant (meet a b d e)
    (cross (cross b c) (cross e (meet e c a d)))
    (cross (cross c d) (cross (meet e c a d) a)) = _
  simp only [pascal_join_left,pascal_join_right,cross_scale_right,cross_sharing_endpoint,
    scale_scale,determinant_scale_second_third,determinant_meet_endpoint]

private def combination {K : Type*} [CommRing K]
    (f x y z : Homogeneous K) : Homogeneous K :=
  (x.1*f.1+y.1*f.2.1+z.1*f.2.2,
    x.2.1*f.1+y.2.1*f.2.1+z.2.1*f.2.2,
    x.2.2*f.1+y.2.2*f.2.1+z.2.2*f.2.2)

private theorem right_double_cross_coordinates {K : Type*} [CommRing K]
    (u v f : Homogeneous K) :
    cross u (cross v f) =
      combination f (cross u (cross v (1,0,0))) (cross u (cross v (0,1,0)))
        (cross u (cross v (0,0,1))) := by
  apply Prod.ext
  · simp [cross,combination]
    ring
  · apply Prod.ext <;> simp [cross,combination] <;> ring

private theorem left_double_cross_coordinates {K : Type*} [CommRing K]
    (u v f : Homogeneous K) :
    cross u (cross f v) =
      combination f (cross u (cross (1,0,0) v)) (cross u (cross (0,1,0) v))
        (cross u (cross (0,0,1) v)) := by
  apply Prod.ext
  · simp [cross,combination]
    ring
  · apply Prod.ext <;> simp [cross,combination] <;> ring

private theorem determinant_same_coordinates_quadratic {K : Type*} [CommRing K]
    (p x₁ x₂ x₃ y₁ y₂ y₃ f : Homogeneous K) :
    determinant p (combination f x₁ x₂ x₃) (combination f y₁ y₂ y₃) =
      determinant p x₃ y₃ * f.2.2^2 +
      (determinant p x₁ y₃ + determinant p x₃ y₁) * (f.1*f.2.2) +
      determinant p x₁ y₁ * f.1^2 +
      (determinant p x₂ y₃ + determinant p x₃ y₂) * (f.2.1*f.2.2) +
      (determinant p x₁ y₂ + determinant p x₂ y₁) * (f.1*f.2.1) +
      determinant p x₂ y₂ * f.2.1^2 := by
  simp [determinant,cross,combination]
  ring

private theorem pascal_det_quadratic {K : Type*} [CommRing K]
    (a b c d e : Homogeneous K) :
    ∃ k₀ k₁ k₂ k₃ k₄ k₅ : K, ∀ f : Homogeneous K,
      pascalDeterminant a b c d e f =
        k₀*f.2.2^2+k₁*(f.1*f.2.2)+k₂*f.1^2+
        k₃*(f.2.1*f.2.2)+k₄*(f.1*f.2.1)+k₅*f.2.1^2 := by
  let p := meet a b d e
  let x (f : Homogeneous K) := cross (cross b c) (cross e f)
  let y (f : Homogeneous K) := cross (cross c d) (cross f a)
  let i : Homogeneous K := (1,0,0)
  let j : Homogeneous K := (0,1,0)
  let k : Homogeneous K := (0,0,1)
  refine ⟨determinant p (x k) (y k),
    determinant p (x i) (y k) + determinant p (x k) (y i),
    determinant p (x i) (y i),
    determinant p (x j) (y k) + determinant p (x k) (y j),
    determinant p (x i) (y j) + determinant p (x j) (y i),
    determinant p (x j) (y j), ?_⟩
  intro f
  change determinant p (x f) (y f) = _
  have hx : x f = combination f (x i) (x j) (x k) :=
    right_double_cross_coordinates (cross b c) e f
  have hy : y f = combination f (y i) (y j) (y k) :=
    left_double_cross_coordinates (cross c d) a f
  -- Congruence changes only the two variable columns, including at basis vectors.
  calc
    determinant p (x f) (y f) = determinant p
        (combination f (x i) (x j) (x k)) (combination f (y i) (y j) (y k)) :=
      congrArg₂ (determinant p) hx hy
    _ = _ := determinant_same_coordinates_quadratic p (x i) (x j) (x k) (y i) (y j) (y k) f

/-- If the opposite-side determinant vanishes everywhere along a parametrized
sixth anchor, the parameters satisfy a conic equation with nonzero coefficients. -/
theorem conic_of_pascal_identity {K V : Type*} [CommRing K] [NoZeroDivisors K]
    (a b c d e : Homogeneous K) (p q : V → K)
    (hed : determinant e a d ≠ 0) (hcb : determinant c b e ≠ 0)
    (hae : determinant a e c ≠ 0) (hdc : determinant d c a ≠ 0)
    (hab : determinant a b d ≠ 0) (hec : determinant e c d ≠ 0)
    (h : ∀ t, pascalDeterminant a b c d e (liftPoint (p t) (q t)) = 0) :
    ∃ k₀ k₁ k₂ k₃ k₄ k₅ : K,
      ¬ (k₀ = 0 ∧ k₁ = 0 ∧ k₂ = 0 ∧ k₃ = 0 ∧ k₄ = 0 ∧ k₅ = 0) ∧
      ∀ t, k₀+k₁*p t+k₂*(p t)^2+k₃*q t+k₄*(p t*q t)+k₅*(q t)^2 = 0 := by
  obtain ⟨k₀,k₁,k₂,k₃,k₄,k₅,hQuad⟩ := pascal_det_quadratic a b c d e
  refine ⟨k₀,k₁,k₂,k₃,k₄,k₅,?_,?_⟩
  · rintro ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
    have hZero := hQuad (meet e c a d)
    rw [pascal_det_at_side_intersection] at hZero
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hed hcb) (mul_ne_zero hae hdc))
      (neg_ne_zero.mpr (mul_ne_zero hab hec)))
      (by simpa only [h₀,h₁,h₂,h₃,h₄,h₅,zero_mul,zero_add] using hZero)
  · intro t
    simpa only [hQuad,liftPoint,one_pow,mul_one] using h t

#print axioms conic_of_pascal_identity

end Erdos101GenericAnchors
