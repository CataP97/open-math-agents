import Erdos101ParabolaCodes
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A formal quadratic specialization of secant-incidence identities on nonlinear polynomial graphs. -/

namespace Erdos101GenericAnchors

def mapPoint {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (p : Homogeneous K) : Homogeneous L :=
  (f p.1, f p.2.1, f p.2.2)

@[simp] theorem map_liftPoint {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (x y : K) : mapPoint f (liftPoint x y) = liftPoint (f x) (f y) := by
  simp [mapPoint, liftPoint]

@[simp] theorem map_cross {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (x y : Homogeneous K) : mapPoint f (cross x y) = cross (mapPoint f x) (mapPoint f y) := by
  simp [mapPoint, cross]

@[simp] theorem map_meet {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (a b c d : Homogeneous K) :
    mapPoint f (meet a b c d) = meet (mapPoint f a) (mapPoint f b) (mapPoint f c) (mapPoint f d) := by
  simp [meet]

@[simp] theorem map_determinant {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (a b c : Homogeneous K) :
    f (determinant a b c) = determinant (mapPoint f a) (mapPoint f b) (mapPoint f c) := by
  simp [determinant, cross, mapPoint]

@[simp] theorem Witness.map_eval {V K L : Type*} [CommRing K] [CommRing L]
    (w : Witness V) (f : K →+* L) (v : V × Fin 2 → K) :
    mapPoint f (w.eval v) = w.eval (fun j => f (v j)) := by
  cases w <;> simp only [Witness.eval, anchorPoint, map_liftPoint, map_meet]

noncomputable def curveCoordinates {V K : Type*} [CommRing K] [Algebra ℚ K]
    (x y : Polynomial ℚ) (s : V → K) (z : V × Fin 2) : K :=
  if z.2 = 0 then Polynomial.aeval (s z.1) x else Polynomial.aeval (s z.1) y

@[simp] theorem curveCoordinates_zero {V K : Type*} [CommRing K] [Algebra ℚ K]
    (x y : Polynomial ℚ) (s : V → K) (a : V) :
    curveCoordinates x y s (a, 0) = Polynomial.aeval (s a) x := by
  simp [curveCoordinates]

@[simp] theorem curveCoordinates_one {V K : Type*} [CommRing K] [Algebra ℚ K]
    (x y : Polynomial ℚ) (s : V → K) (a : V) :
    curveCoordinates x y s (a, 1) = Polynomial.aeval (s a) y := by
  simp [curveCoordinates]

private theorem map_curveCoordinates {V K L : Type*}
    [CommRing K] [Algebra ℚ K] [CommRing L] [Algebra ℚ L]
    (x y : Polynomial ℚ) (g : K →ₐ[ℚ] L) (s : V → K) :
    (fun j => g (curveCoordinates x y s j)) = curveCoordinates x y (fun a => g (s a)) := by
  funext j
  obtain ⟨a,i⟩ := j
  fin_cases i <;> simp [← Polynomial.aeval_algHom_apply g]

private noncomputable def curveDeterminant {V : Type*} (x y : Polynomial ℚ)
    (u v w : Witness V) : MvPolynomial V ℚ :=
  let coords := curveCoordinates x y MvPolynomial.X
  determinant (u.eval coords) (v.eval coords) (w.eval coords)

private theorem eval_curveDeterminant {V K : Type*} [CommRing K] [Algebra ℚ K]
    (x y : Polynomial ℚ) (u v w : Witness V) (t : V → K) :
    MvPolynomial.aeval t (curveDeterminant x y u v w) =
      determinant (u.eval (curveCoordinates x y t)) (v.eval (curveCoordinates x y t))
        (w.eval (curveCoordinates x y t)) := by
  let coords : V × Fin 2 → MvPolynomial V ℚ := curveCoordinates x y MvPolynomial.X
  change (MvPolynomial.aeval t).toRingHom
    (determinant (u.eval coords) (v.eval coords) (w.eval coords)) = _
  rw [map_determinant, Witness.map_eval, Witness.map_eval, Witness.map_eval]
  have hCoord : (fun j => (MvPolynomial.aeval t).toRingHom (coords j)) = curveCoordinates x y t := by
    change (fun j => MvPolynomial.aeval t (coords j)) = _
    simpa only [coords, MvPolynomial.aeval_X] using
      (map_curveCoordinates x y (MvPolynomial.aeval t) MvPolynomial.X)
  rw [hCoord]

/-- A witness determinant vanishing for independent curve parameters
vanishes as a polynomial identity, in any rational algebra. -/
theorem curve_specialization {V K : Type*} [CommRing K] [Algebra ℚ K]
    {x y : Polynomial ℚ} {s : V → ℝ} (hInd : AlgebraicIndependent ℚ s)
    {u v w : Witness V}
    (h : determinant (u.eval (curveCoordinates x y s)) (v.eval (curveCoordinates x y s))
      (w.eval (curveCoordinates x y s)) = 0) (target : V → K) :
    determinant (u.eval (curveCoordinates x y target)) (v.eval (curveCoordinates x y target))
      (w.eval (curveCoordinates x y target)) = 0 := by
  have hZero : curveDeterminant x y u v w = 0 :=
    hInd (by rw [eval_curveDeterminant, h, map_zero])
  rw [← eval_curveDeterminant x y u v w target, hZero, map_zero]

noncomputable def graphCoordinates {V K : Type*} [CommRing K] [Algebra ℚ K]
    (f : Polynomial ℚ) (s : V → K) (z : V × Fin 2) : K :=
  curveCoordinates Polynomial.X f s z

@[simp] theorem graphCoordinates_zero {V K : Type*} [CommRing K] [Algebra ℚ K]
    (f : Polynomial ℚ) (s : V → K) (a : V) : graphCoordinates f s (a, 0) = s a := by
  simp [graphCoordinates]

@[simp] theorem graphCoordinates_one {V K : Type*} [CommRing K] [Algebra ℚ K]
    (f : Polynomial ℚ) (s : V → K) (a : V) :
    graphCoordinates f s (a, 1) = Polynomial.aeval (s a) f := by
  simp [graphCoordinates]

theorem graph_specialization {V K : Type*} [CommRing K] [Algebra ℚ K]
    {f : Polynomial ℚ} {s : V → ℝ} (hInd : AlgebraicIndependent ℚ s)
    {u v w : Witness V}
    (h : determinant (u.eval (graphCoordinates f s)) (v.eval (graphCoordinates f s))
      (w.eval (graphCoordinates f s)) = 0) (target : V → K) :
    determinant (u.eval (graphCoordinates f target)) (v.eval (graphCoordinates f target))
      (w.eval (graphCoordinates f target)) = 0 :=
  curve_specialization hInd (x := Polynomial.X) (y := f) h target

private def affineFrame {K : Type*} [CommRing K] (s x m t y : K) (p : Homogeneous K) :
    Homogeneous K :=
  (s * p.1 + x * p.2.2, m * p.1 + t * p.2.1 + y * p.2.2, p.2.2)

private def frameCoordinates {V K : Type*} [CommRing K]
    (s x m t y : K) (v : V × Fin 2 → K) (j : V × Fin 2) : K :=
  if j.2 = 0 then s * v (j.1,0) + x else m * v (j.1,0) + t * v (j.1,1) + y

private def scalePoint {K : Type*} [CommRing K] (r : K) (p : Homogeneous K) :
    Homogeneous K :=
  (r * p.1, r * p.2.1, r * p.2.2)

private theorem meet_frame {K : Type*} [CommRing K] (s x m t y : K) (a b c d : Homogeneous K) :
    meet (affineFrame s x m t y a) (affineFrame s x m t y b)
      (affineFrame s x m t y c) (affineFrame s x m t y d) =
      scalePoint (s*t) (affineFrame s x m t y (meet a b c d)) := by
  apply Prod.ext
  · simp only [meet, cross, affineFrame, scalePoint]
    ring
  · apply Prod.ext <;> simp only [meet, cross, affineFrame, scalePoint] <;> ring

private theorem determinant_frame {K : Type*} [CommRing K] (s x m t y : K)
    (a b c : Homogeneous K) :
    determinant (affineFrame s x m t y a) (affineFrame s x m t y b) (affineFrame s x m t y c) =
      (s*t) * determinant a b c := by
  simp only [determinant, cross, affineFrame]
  ring

private theorem determinant_scale {K : Type*} [CommRing K] (r s t : K)
    (a b c : Homogeneous K) :
    determinant (scalePoint r a) (scalePoint s b) (scalePoint t c) =
      (r*s*t) * determinant a b c := by
  simp only [determinant, cross, scalePoint]
  ring

private theorem determinant_frame_iff {V K : Type*} [CommRing K] [NoZeroDivisors K] [Nontrivial K]
    {s t : K} (hs : s ≠ 0) (ht : t ≠ 0) (x m y : K) (v : V × Fin 2 → K)
    (a b c : Witness V) :
    determinant (a.eval (frameCoordinates s x m t y v)) (b.eval (frameCoordinates s x m t y v))
      (c.eval (frameCoordinates s x m t y v)) = 0 ↔
    determinant (a.eval v) (b.eval v) (c.eval v) = 0 := by
  have hAnchor (z : V) : anchorPoint (frameCoordinates s x m t y v) z =
      affineFrame s x m t y (anchorPoint v z) := by
    simp [anchorPoint, liftPoint, frameCoordinates, affineFrame]
  have hEval (w : Witness V) : ∃ r : K, r ≠ 0 ∧ w.eval (frameCoordinates s x m t y v) =
      scalePoint r (affineFrame s x m t y (w.eval v)) := by
    cases w with
    | anchor z => exact ⟨1, one_ne_zero, by simp [Witness.eval, hAnchor, scalePoint]⟩
    | intersection a b c d =>
        exact ⟨s*t, mul_ne_zero hs ht, by simp only [Witness.eval, hAnchor, meet_frame]⟩
  obtain ⟨ra, hra, ha⟩ := hEval a
  obtain ⟨rb, hrb, hb⟩ := hEval b
  obtain ⟨rc, hrc, hc⟩ := hEval c
  rw [ha, hb, hc, determinant_scale, determinant_frame]
  simp [mul_eq_zero, hra, hrb, hrc, hs, ht]

private theorem quadratic_decomposition {K : Type*} [CommRing K] [Algebra ℚ K]
    (f : Polynomial ℚ) (z : K) :
    Polynomial.aeval z f = z^2 * Polynomial.aeval z f.divX.divX +
      algebraMap ℚ K (f.coeff 1) * z + algebraMap ℚ K (f.coeff 0) := by
  have hp : (Polynomial.X : Polynomial ℚ)^2 * f.divX.divX +
      Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 0) = f := by
    calc
      _ = Polynomial.X * (Polynomial.X * f.divX.divX + Polynomial.C (f.divX.coeff 0)) +
          Polynomial.C (f.coeff 0) := by rw [Polynomial.coeff_divX, zero_add]; ring
      _ = Polynomial.X * f.divX + Polynomial.C (f.coeff 0) := by
        rw [Polynomial.X_mul_divX_add f.divX]
      _ = f := Polynomial.X_mul_divX_add f
  simpa only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] using
    (congrArg (Polynomial.aeval z) hp).symm

/-- At a rational parameter the first horizontal Taylor coefficient is
nonzero, and the first two Taylor vectors are linearly independent. -/
def HasNondegenerateJet (x y : Polynomial ℚ) : Prop :=
  ∃ r : ℚ, let g := Polynomial.taylor r x; let f := Polynomial.taylor r y
    g.coeff 1 ≠ 0 ∧ g.coeff 1 * f.coeff 2 - f.coeff 1 * g.coeff 2 ≠ 0

private noncomputable def curveWronskian (g f : Polynomial ℚ) : Polynomial ℚ :=
  g.derivative*f.derivative.derivative - f.derivative*g.derivative.derivative

private theorem wronskian_ne_zero_of_degree_lt {g f : Polynomial ℚ}
    (hg : 0 < g.natDegree) (hgf : g.natDegree < f.natDegree) :
    curveWronskian g f ≠ 0 := by
  have hg' : g.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr hg.ne'
  have hf'' : f.derivative.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by
    rw [Polynomial.natDegree_derivative]
    omega)
  by_cases hLow : g.natDegree < 2
  · have hg'' : g.derivative.derivative = 0 := Polynomial.derivative_eq_zero.mpr (by
      rw [Polynomial.natDegree_derivative]
      omega)
    simpa [curveWronskian,hg''] using mul_ne_zero hg' hf''
  have hD : g.derivative.natDegree+f.derivative.derivative.natDegree =
      f.derivative.natDegree+g.derivative.derivative.natDegree := by
    simp only [Polynomial.natDegree_derivative]
    omega
  intro hZero
  have h := congrArg (fun p : Polynomial ℚ =>
    p.coeff (g.derivative.natDegree+f.derivative.derivative.natDegree)) hZero
  rw [curveWronskian,Polynomial.coeff_sub,Polynomial.coeff_mul_degree_add_degree,
    hD,Polynomial.coeff_mul_degree_add_degree,Polynomial.coeff_zero] at h
  simp only [Polynomial.leadingCoeff_derivative,Polynomial.natDegree_derivative] at h
  have hG1 : 1 ≤ g.natDegree := hg
  have hF1 : 1 ≤ f.natDegree := hg.trans hgf
  rw [Nat.cast_sub hG1,Nat.cast_sub hF1,Nat.cast_one] at h
  have hTop : g.leadingCoeff*f.leadingCoeff*(g.natDegree:ℚ)*(f.natDegree:ℚ)*
      ((f.natDegree:ℚ)-(g.natDegree:ℚ)) = 0 := by
    linear_combination h
  have hg0 : g ≠ 0 := by intro he; simp [he] at hg
  have hf0 : f ≠ 0 := by intro he; simp [he] at hgf
  have hgN : (g.natDegree:ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  have hfN : (f.natDegree:ℚ) ≠ 0 := by exact_mod_cast (hg.trans hgf).ne'
  have hlt : (g.natDegree:ℚ) < (f.natDegree:ℚ) := by exact_mod_cast hgf
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg0)
      (Polynomial.leadingCoeff_ne_zero.mpr hf0)) hgN) hfN)
    (sub_ne_zero.mpr hlt.ne') hTop

private theorem wronskian_ne_zero_of_degrees_ne {g f : Polynomial ℚ}
    (hg : 0 < g.natDegree) (hf : 0 < f.natDegree) (hne : g.natDegree ≠ f.natDegree) :
    curveWronskian g f ≠ 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact wronskian_ne_zero_of_degree_lt hg hlt
  · intro he
    apply wronskian_ne_zero_of_degree_lt hf hgt
    unfold curveWronskian at he ⊢
    linear_combination -he

private theorem wronskian_ne_zero_of_not_affine {g f : Polynomial ℚ}
    (hg : 0 < g.natDegree) (hAffine : ∀ a b : ℚ, f ≠ Polynomial.C a*g+Polynomial.C b) :
    curveWronskian g f ≠ 0 := by
  have hf : 0 < f.natDegree := by
    by_contra! h
    apply hAffine 0 (f.coeff 0)
    simpa using Polynomial.eq_C_of_natDegree_le_zero h
  by_cases hEqual : g.natDegree = f.natDegree
  · let a := f.leadingCoeff/g.leadingCoeff
    let q := f-Polynomial.C a*g
    have hq : 0 < q.natDegree := by
      by_contra! hq₀
      apply hAffine a (q.coeff 0)
      have h := Polynomial.eq_C_of_natDegree_le_zero hq₀
      change f-Polynomial.C a*g = Polynomial.C (q.coeff 0) at h
      simpa only [add_comm] using sub_eq_iff_eq_add.mp h
    have hle : q.natDegree ≤ g.natDegree :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le hEqual.ge (Polynomial.natDegree_C_mul_le a g))
    have hfTop : f.coeff g.natDegree = f.leadingCoeff := by rw [hEqual,Polynomial.coeff_natDegree]
    have hg0 : g ≠ 0 := by intro h; simp [h] at hg
    have hProd : a*g.leadingCoeff = f.leadingCoeff :=
      div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hg0)
    have h0 : q.coeff g.natDegree = 0 := by
      simp only [q,Polynomial.coeff_sub,Polynomial.coeff_C_mul,hfTop,Polynomial.coeff_natDegree,
        hProd,sub_self]
    have hlt : q.natDegree < g.natDegree := by
      by_contra! hge
      rw [← le_antisymm hle hge,Polynomial.coeff_natDegree] at h0
      apply Polynomial.leadingCoeff_ne_zero.mpr _ h0
      intro he
      simp [he] at hq
    have hW : curveWronskian g q = curveWronskian g f := by
      simp only [curveWronskian,q,Polynomial.derivative_sub,Polynomial.derivative_C_mul]
      ring
    rw [← hW]
    exact wronskian_ne_zero_of_degrees_ne hg hq hlt.ne'
  · exact wronskian_ne_zero_of_degrees_ne hg hf hEqual

private theorem derivative_twice_eq_hasse (p : Polynomial ℚ) :
    p.derivative.derivative = 2 • Polynomial.hasseDeriv 2 p := by
  have h := congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℚ) (k := 2)) p
  simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,Nat.factorial,
    Nat.mul_one,one_mul,LinearMap.smul_apply] using h.symm

/-- A nonconstant horizontal polynomial and a vertical polynomial that
is not affine in it always have a nondegenerate jet at a rational point. -/
theorem polynomial_curve_has_jet_of_not_affine {g f : Polynomial ℚ}
    (hg : 0 < g.natDegree) (hAffine : ∀ a b : ℚ, f ≠ Polynomial.C a*g+Polynomial.C b) :
    HasNondegenerateJet g f := by
  have hW := wronskian_ne_zero_of_not_affine hg hAffine
  have hD : g.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr hg.ne'
  have hProduct : g.derivative*curveWronskian g f ≠ 0 := mul_ne_zero hD hW
  have hExists : ∃ r : ℚ, (g.derivative*curveWronskian g f).eval r ≠ 0 := by
    by_contra! h
    exact hProduct (Polynomial.zero_of_eval_zero _ h)
  obtain ⟨r,hr⟩ := hExists
  rw [Polynomial.eval_mul] at hr
  have hFirst : g.derivative.eval r ≠ 0 := fun h => hr (by rw [h,zero_mul])
  have hEval : (curveWronskian g f).eval r ≠ 0 := fun h => hr (by rw [h,mul_zero])
  have hSecond (p : Polynomial ℚ) :
      p.derivative.derivative.eval r = 2*((Polynomial.taylor r p).coeff 2) := by
    rw [derivative_twice_eq_hasse,Polynomial.taylor_coeff]
    simp [two_mul]
  refine ⟨r,by simpa only [Polynomial.taylor_coeff_one] using hFirst,?_⟩
  intro h
  apply hEval
  simp only [curveWronskian,Polynomial.eval_sub,Polynomial.eval_mul,hSecond,
    ← Polynomial.taylor_coeff_one]
  linear_combination 2*h

#print axioms polynomial_curve_has_jet_of_not_affine

theorem polynomial_graph_has_jet {f : Polynomial ℚ} (hf : 2 ≤ f.natDegree) :
    HasNondegenerateJet Polynomial.X f := by
  apply polynomial_curve_has_jet_of_not_affine (by simp)
  intro a b h
  have hBound : (Polynomial.C a*Polynomial.X+Polynomial.C b).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le a _).trans (by simp)) (by simp))
  rw [h] at hf
  omega

theorem semicubical_curve_has_jet :
    HasNondegenerateJet ((Polynomial.X : Polynomial ℚ)^2) (Polynomial.X^3) := by
  refine ⟨1, ?_⟩
  simp only [Polynomial.taylor_X_pow,Polynomial.coeff_X_add_C_pow]
  norm_num

private theorem linear_decomposition {K : Type*} [CommRing K] [Algebra ℚ K]
    (f : Polynomial ℚ) (z : K) :
    Polynomial.aeval z f = z * Polynomial.aeval z f.divX + algebraMap ℚ K (f.coeff 0) := by
  simpa only [map_add,map_mul,Polynomial.aeval_X,Polynomial.aeval_C] using
    (congrArg (Polynomial.aeval z) (Polynomial.X_mul_divX_add f)).symm

private theorem aeval_taylor {K : Type*} [CommRing K] [Algebra ℚ K]
    (f : Polynomial ℚ) (r : ℚ) (z : K) :
    Polynomial.aeval z (Polynomial.taylor r f) = Polynomial.aeval (z+algebraMap ℚ K r) f := by
  simp [Polynomial.taylor_apply,Polynomial.aeval_def,Polynomial.eval₂_comp]

/-- Vanishing on a polynomially parametrized curve with a nondegenerate
quadratic jet implies vanishing on the unit parabola. -/
theorem parabola_of_curve_identity {V : Type*} {x y : Polynomial ℚ}
    (hJet : HasNondegenerateJet x y) {u v w : Witness V}
    (h : ∀ target : V → Polynomial ℝ,
      determinant (u.eval (curveCoordinates x y target)) (v.eval (curveCoordinates x y target))
        (w.eval (curveCoordinates x y target)) = 0) (a : V → ℝ) :
    determinant (u.eval (parabolaCoordinates a)) (v.eval (parabolaCoordinates a))
      (w.eval (parabolaCoordinates a)) = 0 := by
  obtain ⟨r,hx,hxy⟩ := hJet
  let g := Polynomial.taylor r x
  let f := Polynomial.taylor r y
  change g.coeff 1 ≠ 0 at hx
  change g.coeff 1*f.coeff 2-f.coeff 1*g.coeff 2 ≠ 0 at hxy
  let slope := f.coeff 1/g.coeff 1
  let q := f-Polynomial.C slope*g
  have hSlope : slope*g.coeff 1 = f.coeff 1 := div_mul_cancel₀ _ hx
  have hLin : q.coeff 1 = 0 := by
    simp [q,Polynomial.coeff_C_mul,hSlope]
  have hQuad : q.coeff 2 ≠ 0 := by
    intro h0
    have hCoef : f.coeff 2-slope*g.coeff 2 = 0 := by
      simpa [q,Polynomial.coeff_C_mul] using h0
    apply hxy
    calc
      _ = g.coeff 1*(f.coeff 2-slope*g.coeff 2) := by rw [← hSlope]; ring
      _ = 0 := by rw [hCoef,mul_zero]
  have hConst : q.coeff 0 = f.coeff 0-slope*g.coeff 0 := by simp [q]
  let e : Polynomial ℝ := Polynomial.X
  let cast : ℚ →+* Polynomial ℝ := algebraMap ℚ (Polynomial ℝ)
  let z (p : V) := e*Polynomial.C (a p)
  let target (p : V) := z p+cast r
  let normalized (j : V × Fin 2) : Polynomial ℝ :=
    if j.2 = 0 then Polynomial.C (a j.1) * Polynomial.aeval (z j.1) g.divX
    else (Polynomial.C (a j.1))^2 * Polynomial.aeval (z j.1) q.divX.divX
  have hY (T : Polynomial ℝ) : Polynomial.aeval T f =
      cast slope * (T*Polynomial.aeval T g.divX) +
        T^2 * Polynomial.aeval T q.divX.divX + cast (f.coeff 0) := by
    have hQ : Polynomial.aeval T q =
        Polynomial.aeval T f - cast slope * Polynomial.aeval T g := by
      simp [q,cast]
    have hD := quadratic_decomposition q T
    rw [hQ,hLin,hConst,map_zero,zero_mul,add_zero,map_sub,map_mul,linear_decomposition g T] at hD
    change Polynomial.aeval T f-cast slope*(T*Polynomial.aeval T g.divX+cast (g.coeff 0)) =
      T^2*Polynomial.aeval T q.divX.divX + (cast (f.coeff 0)-cast slope*cast (g.coeff 0)) at hD
    linear_combination hD
  have hFrame : curveCoordinates x y target =
      frameCoordinates e (cast (g.coeff 0)) (cast slope*e) (e^2) (cast (f.coeff 0)) normalized := by
    funext j
    obtain ⟨p,i⟩ := j
    fin_cases i
    · change Polynomial.aeval (target p) x =
        e*(Polynomial.C (a p)*Polynomial.aeval (z p) g.divX)+cast (g.coeff 0)
      rw [show Polynomial.aeval (target p) x = Polynomial.aeval (z p) g from
          (aeval_taylor x r (z p)).symm,linear_decomposition]
      simp only [z,mul_assoc,cast]
    · change Polynomial.aeval (target p) y =
        (cast slope*e)*(Polynomial.C (a p)*Polynomial.aeval (z p) g.divX) +
          e^2*((Polynomial.C (a p))^2*Polynomial.aeval (z p) q.divX.divX) + cast (f.coeff 0)
      rw [← aeval_taylor y r (z p),hY]
      dsimp [z]
      ring
  have he : e ≠ 0 := Polynomial.X_ne_zero
  have hIdentity := h target
  rw [hFrame] at hIdentity
  have hNormal := (determinant_frame_iff he (pow_ne_zero 2 he)
    (cast (g.coeff 0)) (cast slope*e) (cast (f.coeff 0)) normalized u v w).mp hIdentity
  let ev : Polynomial ℝ →ₐ[ℚ] ℝ := (Polynomial.aeval (0 : ℝ)).restrictScalars ℚ
  let b₁ : ℝ := algebraMap ℚ ℝ (g.coeff 1)
  let b₂ : ℝ := algebraMap ℚ ℝ (q.coeff 2)
  have he0 : ev e = 0 := Polynomial.aeval_X _
  have hC (d : ℝ) : ev (Polynomial.C d) = d := by
    change Polynomial.aeval (0 : ℝ) (Polynomial.C d) = _
    simp
  have hz0 (p : V) : ev (z p) = 0 := by simp [z,he0]
  have hEv : (fun j => ev.toRingHom (normalized j)) =
      frameCoordinates b₁ 0 0 b₂ 0 (parabolaCoordinates a) := by
    funext j
    obtain ⟨p,i⟩ := j
    fin_cases i <;> simp [normalized,frameCoordinates,hC,← Polynomial.aeval_algHom_apply ev,hz0,
      ← Polynomial.coeff_zero_eq_aeval_zero',b₁,b₂,Polynomial.coeff_divX,mul_comm]
  have hAfter := congrArg ev.toRingHom hNormal
  rw [map_zero,map_determinant,Witness.map_eval,Witness.map_eval,Witness.map_eval,hEv] at hAfter
  have hb₁ : b₁ ≠ 0 :=
    fun h0 => hx ((algebraMap ℚ ℝ).injective (h0.trans (map_zero _).symm))
  have hb₂ : b₂ ≠ 0 :=
    fun h0 => hQuad ((algebraMap ℚ ℝ).injective (h0.trans (map_zero _).symm))
  exact (determinant_frame_iff hb₁ hb₂ 0 0 0 (parabolaCoordinates a) u v w).mp hAfter

theorem parabola_of_graph_identity {V : Type*} {f : Polynomial ℚ} (hf : 2 ≤ f.natDegree)
    {u v w : Witness V}
    (h : ∀ target : V → Polynomial ℝ,
      determinant (u.eval (graphCoordinates f target)) (v.eval (graphCoordinates f target))
        (w.eval (graphCoordinates f target)) = 0) (a : V → ℝ) :
    determinant (u.eval (parabolaCoordinates a)) (v.eval (parabolaCoordinates a))
      (w.eval (parabolaCoordinates a)) = 0 :=
  parabola_of_curve_identity (polynomial_graph_has_jet hf) h a

#print axioms graph_specialization
#print axioms parabola_of_graph_identity
#print axioms curve_specialization
#print axioms parabola_of_curve_identity

end Erdos101GenericAnchors
