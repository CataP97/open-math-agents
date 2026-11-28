import Erdos101ParabolaCodes
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Polynomial.Wronskian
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

/-- Evaluate a witness directly from homogeneous representatives of its anchors. -/
def Witness.evalHomogeneous {V K : Type*} [CommRing K] (p : V → Homogeneous K) :
    Witness V → Homogeneous K
  | .anchor a => p a
  | .intersection a b c d => meet (p a) (p b) (p c) (p d)

@[simp] theorem Witness.evalHomogeneous_affine {V K : Type*} [CommRing K]
    (w : Witness V) (v : V × Fin 2 → K) :
    w.evalHomogeneous (anchorPoint v) = w.eval v := by
  cases w <;> rfl

@[simp] theorem Witness.map_evalHomogeneous {V K L : Type*} [CommRing K] [CommRing L]
    (w : Witness V) (g : K →+* L) (p : V → Homogeneous K) :
    mapPoint g (w.evalHomogeneous p) = w.evalHomogeneous (fun a => mapPoint g (p a)) := by
  cases w <;> simp [Witness.evalHomogeneous]

private theorem Witness.evalHomogeneous_congr {V K : Type*} [DecidableEq V] [CommRing K]
    (w : Witness V) {p q : V → Homogeneous K} (h : ∀ a ∈ w.support, p a = q a) :
    w.evalHomogeneous p = w.evalHomogeneous q := by
  cases w with
  | anchor a => exact h a (by simp [Witness.support])
  | intersection a b c d =>
      simp only [Witness.evalHomogeneous, h a (by simp [Witness.support]),
        h b (by simp [Witness.support]), h c (by simp [Witness.support]),
        h d (by simp [Witness.support])]

def witnessDeterminant {V K : Type*} [CommRing K] (u v w : Witness V)
    (p : V → Homogeneous K) : K :=
  determinant (u.evalHomogeneous p) (v.evalHomogeneous p) (w.evalHomogeneous p)

@[simp] theorem witnessDeterminant_affine {V K : Type*} [CommRing K] (u v w : Witness V)
    (v₀ : V × Fin 2 → K) :
    witnessDeterminant u v w (anchorPoint v₀) =
      determinant (u.eval v₀) (v.eval v₀) (w.eval v₀) := by
  simp [witnessDeterminant]

@[simp] theorem map_witnessDeterminant {V K L : Type*} [CommRing K] [CommRing L]
    (g : K →+* L) (u v w : Witness V) (p : V → Homogeneous K) :
    g (witnessDeterminant u v w p) = witnessDeterminant u v w (fun a => mapPoint g (p a)) := by
  simp [witnessDeterminant]

private theorem meet_scale {K : Type*} [CommRing K] (s t u v : K) (a b c d : Homogeneous K) :
    meet (scalePoint s a) (scalePoint t b) (scalePoint u c) (scalePoint v d) =
      scalePoint (s*t*u*v) (meet a b c d) := by
  apply Prod.ext
  · simp only [meet,cross,scalePoint]
    ring
  · apply Prod.ext <;> simp only [meet,cross,scalePoint] <;> ring

private theorem witnessDeterminant_frame_iff {V K : Type*} [CommRing K]
    [NoZeroDivisors K] [Nontrivial K] {s t : K} (hs : s ≠ 0) (ht : t ≠ 0)
    (x m y : K) (p : V → Homogeneous K) (u v w : Witness V) :
    witnessDeterminant u v w (fun a => affineFrame s x m t y (p a)) = 0 ↔
      witnessDeterminant u v w p = 0 := by
  have hF (q : Witness V) : ∃ r : K, r ≠ 0 ∧
      q.evalHomogeneous (fun a => affineFrame s x m t y (p a)) =
        scalePoint r (affineFrame s x m t y (q.evalHomogeneous p)) := by
    cases q with
    | anchor a => exact ⟨1,one_ne_zero,by simp [Witness.evalHomogeneous,scalePoint]⟩
    | intersection a b c d =>
        exact ⟨s*t,mul_ne_zero hs ht,by simp only [Witness.evalHomogeneous,meet_frame]⟩
  obtain ⟨a,ha,hU⟩ := hF u
  obtain ⟨b,hb,hV⟩ := hF v
  obtain ⟨c,hc,hW⟩ := hF w
  simp only [witnessDeterminant,hU,hV,hW,determinant_scale,determinant_frame]
  simp [mul_eq_zero,hs,ht,ha,hb,hc]

private theorem witnessDeterminant_scale_iff {V K : Type*} [DecidableEq V] [CommRing K]
    [NoZeroDivisors K] [Nontrivial K] {u v w : Witness V} {s : V → K}
    (hNZ : ∀ a ∈ (u.support ∪ v.support) ∪ w.support, s a ≠ 0)
    (p : V → Homogeneous K) :
    witnessDeterminant u v w (fun a => scalePoint (s a) (p a)) = 0 ↔
      witnessDeterminant u v w p = 0 := by
  have hF (q : Witness V) (hq : ∀ a ∈ q.support, s a ≠ 0) :
      ∃ r : K, r ≠ 0 ∧ q.evalHomogeneous (fun a => scalePoint (s a) (p a)) =
      scalePoint r (q.evalHomogeneous p) := by
    cases q with
    | anchor a => exact ⟨s a,hq a (by simp [Witness.support]),rfl⟩
    | intersection a b c d =>
        have ha : s a ≠ 0 := hq a (by simp [Witness.support])
        have hb : s b ≠ 0 := hq b (by simp [Witness.support])
        have hc : s c ≠ 0 := hq c (by simp [Witness.support])
        have hd : s d ≠ 0 := hq d (by simp [Witness.support])
        refine ⟨s a*s b*s c*s d,mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd,?_⟩
        exact meet_scale (s a) (s b) (s c) (s d) (p a) (p b) (p c) (p d)
  obtain ⟨a,ha,hU⟩ := hF u (fun i hi => hNZ i
    (Finset.mem_union_left _ (Finset.mem_union_left _ hi)))
  obtain ⟨b,hb,hV⟩ := hF v (fun i hi => hNZ i
    (Finset.mem_union_left _ (Finset.mem_union_right _ hi)))
  obtain ⟨c,hc,hW⟩ := hF w (fun i hi => hNZ i (Finset.mem_union_right _ hi))
  simp only [witnessDeterminant,hU,hV,hW,determinant_scale]
  simp [mul_eq_zero,ha,hb,hc]

noncomputable def rationalCurvePoint {V K : Type*} [CommRing K] [Algebra ℚ K]
    (U V₀ W : Polynomial ℚ) (s : V → K) (a : V) : Homogeneous K :=
  (Polynomial.aeval (s a) U, Polynomial.aeval (s a) V₀, Polynomial.aeval (s a) W)

noncomputable def rationalCurveCoordinates {V : Type*} (U V₀ W : Polynomial ℚ) (s : V → ℝ)
    (z : V × Fin 2) : ℝ :=
  let p := rationalCurvePoint U V₀ W s z.1
  if z.2 = 0 then p.1/p.2.2 else p.2.1/p.2.2

theorem rationalCurve_vanishing_iff {V : Type*} [DecidableEq V]
    (U V₀ W : Polynomial ℚ) (s : V → ℝ) (u v w : Witness V)
    (hDen : ∀ a ∈ (u.support ∪ v.support) ∪ w.support, Polynomial.aeval (s a) W ≠ 0) :
    witnessDeterminant u v w (rationalCurvePoint U V₀ W s) = 0 ↔
      determinant (u.eval (rationalCurveCoordinates U V₀ W s))
        (v.eval (rationalCurveCoordinates U V₀ W s)) (w.eval (rationalCurveCoordinates U V₀ W s)) = 0 := by
  let p := anchorPoint (rationalCurveCoordinates U V₀ W s)
  let scale (a : V) := Polynomial.aeval (s a) W
  have hP (a : V) (ha : a ∈ (u.support ∪ v.support) ∪ w.support) :
      rationalCurvePoint U V₀ W s a = scalePoint (scale a) (p a) := by
    simp [p,scale,scalePoint,anchorPoint,rationalCurveCoordinates,rationalCurvePoint,liftPoint,
      ← mul_div_assoc,mul_div_cancel_left₀ _ (hDen a ha)]
  have hU := u.evalHomogeneous_congr (fun a ha => hP a
    (Finset.mem_union_left _ (Finset.mem_union_left _ ha)))
  have hV := v.evalHomogeneous_congr (fun a ha => hP a
    (Finset.mem_union_left _ (Finset.mem_union_right _ ha)))
  have hW := w.evalHomogeneous_congr (fun a ha => hP a (Finset.mem_union_right _ ha))
  have hEq : witnessDeterminant u v w (rationalCurvePoint U V₀ W s) =
      witnessDeterminant u v w (fun a => scalePoint (scale a) (p a)) := by
    simp only [witnessDeterminant,hU,hV,hW]
  rw [hEq,witnessDeterminant_scale_iff hDen]
  simp [p]

private theorem eval_rationalCurveDeterminant {V K : Type*} [CommRing K] [Algebra ℚ K]
    (U V₀ W : Polynomial ℚ) (u v w : Witness V) (t : V → K) :
    MvPolynomial.aeval t (witnessDeterminant u v w (    rationalCurvePoint U V₀ W (MvPolynomial.X : V → MvPolynomial V ℚ))) =
      witnessDeterminant u v w (rationalCurvePoint U V₀ W t) := by
  change (MvPolynomial.aeval t).toRingHom (witnessDeterminant u v w _) = _
  rw [map_witnessDeterminant]
  congr 1
  funext i
  simp [mapPoint,rationalCurvePoint,← Polynomial.aeval_algHom_apply (MvPolynomial.aeval t)]

theorem rationalCurve_specialization {V K : Type*} [CommRing K] [Algebra ℚ K]
    {U V₀ W : Polynomial ℚ} {s : V → ℝ} (hInd : AlgebraicIndependent ℚ s)
    {u v w : Witness V}
    (h : witnessDeterminant u v w (rationalCurvePoint U V₀ W s) = 0) (t : V → K) :
    witnessDeterminant u v w (rationalCurvePoint U V₀ W t) = 0 := by
  have hZero : witnessDeterminant u v w (    rationalCurvePoint U V₀ W (MvPolynomial.X : V → MvPolynomial V ℚ)) = 0 :=
    hInd (by rw [eval_rationalCurveDeterminant,h,map_zero])
  rw [← eval_rationalCurveDeterminant U V₀ W u v w t,hZero,map_zero]

#print axioms rationalCurve_vanishing_iff
#print axioms rationalCurve_specialization

noncomputable def taylorVector (U V W : Polynomial ℚ) (r : ℚ) (k : ℕ) : Homogeneous ℚ :=
  ((Polynomial.taylor r U).coeff k,(Polynomial.taylor r V).coeff k,(Polynomial.taylor r W).coeff k)

/-- A rational parametrization is regular and curved at the indicated
rational parameter in the affine coordinates with denominator W. -/
def HasRationalJet (U V W : Polynomial ℚ) : Prop :=
  ∃ r : ℚ, let p := taylorVector U V W r 0
    let q := taylorVector U V W r 1
    let t := taylorVector U V W r 2
    p.2.2 ≠ 0 ∧ p.2.2*q.1-p.1*q.2.2 ≠ 0 ∧ determinant p q t ≠ 0

theorem rational_jet_of_polynomial_jet {U V : Polynomial ℚ} (h : HasNondegenerateJet U V) :
    HasRationalJet U V 1 := by
  obtain ⟨r,hx,hd⟩ := h
  refine ⟨r,?_⟩
  simpa [taylorVector,determinant,cross,Polynomial.coeff_one,sub_eq_add_neg,add_comm] using
    And.intro hx hd

theorem rational_unit_circle_has_jet :
    HasRationalJet (Polynomial.C 2*Polynomial.X) (1-Polynomial.X^2) (1+Polynomial.X^2) := by
  refine ⟨0,?_⟩
  norm_num [taylorVector,determinant,cross,Polynomial.coeff_C_mul_X,Polynomial.coeff_X_pow,
    Polynomial.coeff_one]

set_option maxHeartbeats 900000 in
/-- A homogeneous witness identity for a rational parametrization with
a curved jet implies the identity on the unit parabola. -/
theorem parabola_of_rational_identity {V : Type*} {U V₀ W : Polynomial ℚ}
    (hJet : HasRationalJet U V₀ W) {u v w : Witness V}
    (h : ∀ s : V → Polynomial ℝ,
      witnessDeterminant u v w (rationalCurvePoint U V₀ W s) = 0) (s : V → ℝ) :
    determinant (u.eval (parabolaCoordinates s)) (v.eval (parabolaCoordinates s))
      (w.eval (parabolaCoordinates s)) = 0 := by
  classical
  obtain ⟨r,hDen,hX,hDet⟩ := hJet
  let g := Polynomial.taylor r U
  let f := Polynomial.taylor r V₀
  let k := Polynomial.taylor r W
  let z₀ := k.coeff 0
  let x₀ := g.coeff 0
  let y₀ := f.coeff 0
  let A := Polynomial.C z₀*g-Polynomial.C x₀*k
  let B := Polynomial.C z₀*f-Polynomial.C y₀*k
  let a₁ := A.coeff 1
  let b₁ := B.coeff 1
  let C := Polynomial.C a₁*B-Polynomial.C b₁*A
  have hz₀ : z₀ ≠ 0 := hDen
  have hA₁ : a₁ ≠ 0 := by
    change z₀*g.coeff 1-x₀*k.coeff 1 ≠ 0 at hX
    simpa only [a₁,A,Polynomial.coeff_sub,Polynomial.coeff_C_mul] using hX
  have hA₀ : A.coeff 0 = 0 := by
    simp only [A,Polynomial.coeff_sub,Polynomial.coeff_C_mul,z₀,x₀]
    ring
  have hB₀ : B.coeff 0 = 0 := by
    simp only [B,Polynomial.coeff_sub,Polynomial.coeff_C_mul,z₀,y₀]
    ring
  have hC₀ : C.coeff 0 = 0 := by
    simp only [C,Polynomial.coeff_sub,Polynomial.coeff_C_mul,hA₀,hB₀,mul_zero,sub_self]
  have hC₁ : C.coeff 1 = 0 := by
    simp only [C,Polynomial.coeff_sub,Polynomial.coeff_C_mul,a₁,b₁]
    ring
  have hC₂ : C.coeff 2 = z₀*determinant (taylorVector U V₀ W r 0)
      (taylorVector U V₀ W r 1) (taylorVector U V₀ W r 2) := by
    simp only [C,A,B,a₁,b₁,z₀,x₀,y₀,g,f,k,taylorVector,determinant,cross,
      Polynomial.coeff_sub,Polynomial.coeff_C_mul]
    ring
  have hc₂ : C.coeff 2 ≠ 0 := by rw [hC₂]; exact mul_ne_zero hz₀ hDet
  let cast : ℚ →+* Polynomial ℝ := algebraMap ℚ (Polynomial ℝ)
  let e : Polynomial ℝ := Polynomial.X
  let z (p : V) := e*Polynomial.C (s p)
  let target (p : V) := z p+cast r
  let normalized (p : V) : Homogeneous (Polynomial ℝ) :=
    (Polynomial.C (s p) * Polynomial.aeval (z p) A.divX,
      (Polynomial.C (s p))^2 * Polynomial.aeval (z p) C.divX.divX,
      Polynomial.aeval (z p) k)
  have hOriginal (p : V) : rationalCurvePoint U V₀ W target p =
      (Polynomial.aeval (z p) g,Polynomial.aeval (z p) f,Polynomial.aeval (z p) k) := by
    simp only [rationalCurvePoint,target,cast,g,f,k,aeval_taylor]
  have hTransform (p : V) :
      affineFrame (cast z₀) (-cast x₀) (-cast b₁*cast z₀) (cast a₁*cast z₀)
        (cast b₁*cast x₀-cast a₁*cast y₀) (rationalCurvePoint U V₀ W target p) =
      (Polynomial.aeval (z p) A,Polynomial.aeval (z p) C,Polynomial.aeval (z p) k) := by
    simp only [hOriginal,affineFrame,A,B,C,map_mul,map_sub,Polynomial.aeval_C,cast]
    apply Prod.ext
    · ring
    · apply Prod.ext
      · ring
      · rfl
  have hFrame :
      (fun p => affineFrame (cast z₀) (-cast x₀) (-cast b₁*cast z₀) (cast a₁*cast z₀)
        (cast b₁*cast x₀-cast a₁*cast y₀) (rationalCurvePoint U V₀ W target p)) =
      fun p => affineFrame e 0 0 (e^2) 0 (normalized p) := by
    funext p
    rw [hTransform,linear_decomposition A (z p),quadratic_decomposition C (z p),hA₀,hC₀,hC₁]
    simp only [map_zero,zero_mul,add_zero,affineFrame,normalized,z,mul_assoc,mul_pow,zero_add]
  have castNZ {q : ℚ} (hq : q ≠ 0) : cast q ≠ 0 :=
    fun hq₀ => hq (cast.injective (hq₀.trans (map_zero _).symm))
  have hChanged := (witnessDeterminant_frame_iff (castNZ hz₀)
    (mul_ne_zero (castNZ hA₁) (castNZ hz₀)) (-cast x₀) (-cast b₁*cast z₀)
      (cast b₁*cast x₀-cast a₁*cast y₀) (rationalCurvePoint U V₀ W target) u v w).mpr (h target)
  rw [hFrame] at hChanged
  have he : e ≠ 0 := Polynomial.X_ne_zero
  have hNormal := (witnessDeterminant_frame_iff he (pow_ne_zero 2 he) 0 0 0 normalized u v w).mp hChanged
  let ev : Polynomial ℝ →ₐ[ℚ] ℝ := (Polynomial.aeval (0 : ℝ)).restrictScalars ℚ
  let d : ℝ := algebraMap ℚ ℝ z₀
  let x : ℝ := algebraMap ℚ ℝ a₁
  let y : ℝ := algebraMap ℚ ℝ (C.coeff 2)
  have hd : d ≠ 0 := fun h0 => hz₀ ((algebraMap ℚ ℝ).injective (h0.trans (map_zero _).symm))
  have hx : x ≠ 0 := fun h0 => hA₁ ((algebraMap ℚ ℝ).injective (h0.trans (map_zero _).symm))
  have hy : y ≠ 0 := fun h0 => hc₂ ((algebraMap ℚ ℝ).injective (h0.trans (map_zero _).symm))
  have he0 : ev e = 0 := Polynomial.aeval_X _
  have hConst (a : ℝ) : ev (Polynomial.C a) = a := by
    change Polynomial.aeval (0 : ℝ) (Polynomial.C a) = _
    simp
  have hz (p : V) : ev (z p) = 0 := by simp [z,he0]
  have hValue :
      (fun p => mapPoint ev.toRingHom (normalized p)) =
        fun p => (x*s p,y*(s p)^2,d) := by
    funext p
    change (ev (normalized p).1,ev (normalized p).2.1,ev (normalized p).2.2) = _
    simp only [normalized,map_mul,map_pow,hConst,← Polynomial.aeval_algHom_apply ev,hz,
      ← Polynomial.coeff_zero_eq_aeval_zero',Polynomial.coeff_divX,x,a₁,y,d,z₀]
    apply Prod.ext
    · ring
    · apply Prod.ext
      · ring
      · rfl
  have hAfter := congrArg ev.toRingHom hNormal
  rw [map_zero,map_witnessDeterminant,hValue] at hAfter
  let p := anchorPoint (parabolaCoordinates s)
  have hScale : (fun a => (x*s a,y*(s a)^2,d)) =
      fun a => scalePoint d (affineFrame (x/d) 0 0 (y/d) 0 (p a)) := by
    funext a
    simp only [scalePoint,affineFrame,p,anchorPoint,parabolaCoordinates_zero,
      parabolaCoordinates_one,liftPoint,zero_mul,add_zero,zero_add,mul_one]
    apply Prod.ext
    · field_simp [hd]
    · apply Prod.ext
      · field_simp [hd]
      · rfl
  rw [hScale] at hAfter
  have hNoScale := (witnessDeterminant_scale_iff (s := fun _ => d)
    (fun _ _ => hd) _).mp hAfter
  have hNoFrame := (witnessDeterminant_frame_iff (div_ne_zero hx hd) (div_ne_zero hy hd)
    0 0 0 p u v w).mp hNoScale
  simpa [p] using hNoFrame

#print axioms parabola_of_rational_identity

private theorem coeff_X_derivative (p : Polynomial ℚ) (k : ℕ) :
    (Polynomial.X*p.derivative).coeff k = (k:ℚ)*p.coeff k := by
  cases k with
  | zero => simp
  | succ k =>
      rw [Polynomial.coeff_X_mul,Polynomial.coeff_derivative]
      push_cast
      ring

private theorem natDegree_X_derivative_le (p : Polynomial ℚ) :
    (Polynomial.X*p.derivative).natDegree ≤ p.natDegree :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun _ h =>
    by rw [coeff_X_derivative,Polynomial.coeff_eq_zero_of_natDegree_lt h,mul_zero])

private theorem wronskian_ne_zero_of_different_degrees {p q : Polynomial ℚ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hDeg : p.natDegree ≠ q.natDegree) :
    Polynomial.wronskian p q ≠ 0 := by
  intro hZero
  have hPoly : p*(Polynomial.X*q.derivative)-(Polynomial.X*p.derivative)*q = 0 := by
    calc
      _ = Polynomial.X*Polynomial.wronskian p q := by
        unfold Polynomial.wronskian
        ring
      _ = 0 := by rw [hZero,mul_zero]
  have h := congrArg (fun a : Polynomial ℚ => a.coeff (p.natDegree+q.natDegree)) hPoly
  rw [Polynomial.coeff_sub,
    Polynomial.coeff_mul_add_eq_of_natDegree_le le_rfl (natDegree_X_derivative_le q),
    Polynomial.coeff_mul_add_eq_of_natDegree_le (natDegree_X_derivative_le p) le_rfl,
    coeff_X_derivative,coeff_X_derivative,Polynomial.coeff_natDegree,Polynomial.coeff_natDegree,
    Polynomial.coeff_zero] at h
  have hCoeff : p.leadingCoeff*q.leadingCoeff*((q.natDegree : ℚ)-(p.natDegree : ℚ))=0 := by
    linear_combination h
  have hNe : (q.natDegree : ℚ) ≠ (p.natDegree : ℚ) := by exact_mod_cast hDeg.symm
  exact mul_ne_zero
    (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp) (Polynomial.leadingCoeff_ne_zero.mpr hq))
    (sub_ne_zero.mpr hNe) hCoeff

private theorem proportional_of_wronskian_zero {p q : Polynomial ℚ} (hp : p ≠ 0)
    (h : Polynomial.wronskian p q = 0) : ∃ a : ℚ, q = Polynomial.C a*p := by
  by_cases hq : q=0
  · exact ⟨0,by simp [hq]⟩
  have hDeg : p.natDegree=q.natDegree := by
    by_contra hN
    exact wronskian_ne_zero_of_different_degrees hp hq hN h
  let a := q.leadingCoeff/p.leadingCoeff
  let r := q-Polynomial.C a*p
  have hMul : a*p.leadingCoeff=q.leadingCoeff :=
    div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hp)
  have hCoeffQ : q.coeff p.natDegree=q.leadingCoeff := by
    rw [hDeg,Polynomial.coeff_natDegree]
  have hZero : r.coeff p.natDegree=0 := by
    simp only [r,Polynomial.coeff_sub,Polynomial.coeff_C_mul,hCoeffQ,Polynomial.coeff_natDegree,
      hMul,sub_self]
  have hLe : r.natDegree ≤ p.natDegree :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hDeg.ge (Polynomial.natDegree_C_mul_le a p))
  have hr : r=0 := by
    by_contra hr
    have hLt : r.natDegree < p.natDegree := by
      by_contra! hGe
      rw [← le_antisymm hLe hGe,Polynomial.coeff_natDegree] at hZero
      exact (Polynomial.leadingCoeff_ne_zero.mpr hr) hZero
    have hWr : Polynomial.wronskian p r = Polynomial.wronskian p q := by
      simp only [Polynomial.wronskian,r,Polynomial.derivative_sub,Polynomial.derivative_C_mul]
      ring
    exact wronskian_ne_zero_of_different_degrees hp hr hLt.ne' (hWr.trans h)
  exact ⟨a,sub_eq_zero.mp hr⟩

private theorem triple_wronskian_ne_zero {U V W : Polynomial ℚ} (hW : W ≠ 0)
    (hU : ∀ a : ℚ, U ≠ Polynomial.C a*W)
    (hV : ∀ a b : ℚ, V ≠ Polynomial.C a*U+Polynomial.C b*W) :
    determinant (U,V,W) (U.derivative,V.derivative,W.derivative)
      (U.derivative.derivative,V.derivative.derivative,W.derivative.derivative) ≠ 0 := by
  let X := Polynomial.wronskian W U
  let Y := Polynomial.wronskian W V
  have hX : X ≠ 0 := by
    intro hx
    obtain ⟨a,ha⟩ := proportional_of_wronskian_zero hW hx
    exact hU a ha
  intro hZero
  have hWr : Polynomial.wronskian X Y =
      W*determinant (U,V,W) (U.derivative,V.derivative,W.derivative)
        (U.derivative.derivative,V.derivative.derivative,W.derivative.derivative) := by
    simp only [X,Y,Polynomial.wronskian,Polynomial.derivative_sub,Polynomial.derivative_mul,
      determinant,cross]
    ring
  rw [hZero,mul_zero] at hWr
  obtain ⟨a,ha⟩ := proportional_of_wronskian_zero hX hWr
  have hz : Polynomial.wronskian W (V-Polynomial.C a*U)=0 := by
    have hEq : Polynomial.wronskian W (V-Polynomial.C a*U)=Y-Polynomial.C a*X := by
      simp only [X,Y,Polynomial.wronskian,Polynomial.derivative_sub,Polynomial.derivative_C_mul]
      ring
    rw [hEq,ha,sub_self]
  obtain ⟨b,hb⟩ := proportional_of_wronskian_zero hW hz
  exact hV a b (by simpa only [add_comm] using sub_eq_iff_eq_add.mp hb)

/-- A rational parametrization with nonconstant U/W and V/W outside
the affine span of U/W has a nondegenerate jet. -/
theorem rational_jet_of_not_affine {U V W : Polynomial ℚ} (hW : W ≠ 0)
    (hU : ∀ a : ℚ, U ≠ Polynomial.C a*W)
    (hV : ∀ a b : ℚ, V ≠ Polynomial.C a*U+Polynomial.C b*W) :
    HasRationalJet U V W := by
  let X := Polynomial.wronskian W U
  let D := determinant (U,V,W) (U.derivative,V.derivative,W.derivative)
    (U.derivative.derivative,V.derivative.derivative,W.derivative.derivative)
  have hX : X ≠ 0 := by
    intro hx
    obtain ⟨a,ha⟩ := proportional_of_wronskian_zero hW hx
    exact hU a ha
  have hD : D ≠ 0 := triple_wronskian_ne_zero hW hU hV
  have hExists : ∃ r : ℚ, (W*X*D).eval r ≠ 0 := by
    by_contra! h
    exact mul_ne_zero (mul_ne_zero hW hX) hD (Polynomial.zero_of_eval_zero _ h)
  obtain ⟨r,hr⟩ := hExists
  rw [Polynomial.eval_mul,Polynomial.eval_mul] at hr
  have hrW : W.eval r ≠ 0 := fun h0 => hr (by rw [h0,zero_mul,zero_mul])
  have hrX : X.eval r ≠ 0 := fun h0 => hr (by rw [h0,mul_zero,zero_mul])
  have hrD : D.eval r ≠ 0 := fun h0 => hr (by rw [h0,mul_zero])
  refine ⟨r, ?_, ?_, ?_⟩
  · simpa [taylorVector,Polynomial.taylor_coeff_zero] using hrW
  · simpa [taylorVector,Polynomial.taylor_coeff_zero,Polynomial.taylor_coeff_one,X,
      Polynomial.wronskian,mul_comm] using hrX
  · intro hz
    have hSecond (p : Polynomial ℚ) :
        p.derivative.derivative.eval r = 2*((Polynomial.taylor r p).coeff 2) := by
      rw [derivative_twice_eq_hasse,Polynomial.taylor_coeff]
      simp [two_mul]
    have hEval : D.eval r =
        2*determinant (taylorVector U V W r 0)
          (taylorVector U V W r 1) (taylorVector U V W r 2) := by
      change (Polynomial.evalRingHom r) (determinant _ _ _) = _
      rw [map_determinant]
      simp only [mapPoint,Polynomial.coe_evalRingHom,taylorVector,Polynomial.taylor_coeff_zero,
        Polynomial.taylor_coeff_one,hSecond,determinant,cross]
      ring
    exact hrD (by rw [hEval,hz,mul_zero])

#print axioms rational_jet_of_not_affine

/-- The polynomial parametrization is the special case W=1 of
the homogeneous specialization. -/
theorem parabola_of_curve_identity {V : Type*} {x y : Polynomial ℚ}
    (hJet : HasNondegenerateJet x y) {u v w : Witness V}
    (h : ∀ target : V → Polynomial ℝ,
      determinant (u.eval (curveCoordinates x y target)) (v.eval (curveCoordinates x y target))
        (w.eval (curveCoordinates x y target)) = 0) (a : V → ℝ) :
    determinant (u.eval (parabolaCoordinates a)) (v.eval (parabolaCoordinates a))
      (w.eval (parabolaCoordinates a)) = 0 := by
  apply parabola_of_rational_identity (rational_jet_of_polynomial_jet hJet) _ a
  intro target
  have hCoords : rationalCurvePoint x y 1 target = anchorPoint (curveCoordinates x y target) := by
    funext p
    simp [rationalCurvePoint,anchorPoint,liftPoint]
  rw [hCoords,witnessDeterminant_affine]
  exact h target

theorem parabola_of_graph_identity {V : Type*} {f : Polynomial ℚ} (hf : 2 ≤ f.natDegree)
    {u v w : Witness V}
    (h : ∀ target : V → Polynomial ℝ,
      determinant (u.eval (graphCoordinates f target)) (v.eval (graphCoordinates f target))
        (w.eval (graphCoordinates f target)) = 0) (a : V → ℝ) :
    determinant (u.eval (parabolaCoordinates a)) (v.eval (parabolaCoordinates a))
      (w.eval (parabolaCoordinates a)) = 0 :=
  parabola_of_curve_identity (polynomial_graph_has_jet hf) h a

#print axioms parabola_of_curve_identity
#print axioms parabola_of_graph_identity

end Erdos101GenericAnchors
