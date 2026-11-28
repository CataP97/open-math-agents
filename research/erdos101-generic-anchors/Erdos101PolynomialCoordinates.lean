import Erdos101ParabolaCodes
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Tactic.FinCases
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

noncomputable def graphCoordinates {V K : Type*} [CommRing K] [Algebra ℚ K]
    (f : Polynomial ℚ) (s : V → K) (z : V × Fin 2) : K :=
  if z.2 = 0 then s z.1 else Polynomial.aeval (s z.1) f

@[simp] theorem graphCoordinates_zero {V K : Type*} [CommRing K] [Algebra ℚ K]
    (f : Polynomial ℚ) (s : V → K) (a : V) : graphCoordinates f s (a, 0) = s a := by
  simp [graphCoordinates]

@[simp] theorem graphCoordinates_one {V K : Type*} [CommRing K] [Algebra ℚ K]
    (f : Polynomial ℚ) (s : V → K) (a : V) :
    graphCoordinates f s (a, 1) = Polynomial.aeval (s a) f := by
  simp [graphCoordinates]

private theorem map_graphCoordinates {V K L : Type*}
    [CommRing K] [Algebra ℚ K] [CommRing L] [Algebra ℚ L]
    (f : Polynomial ℚ) (g : K →ₐ[ℚ] L) (s : V → K) :
    (fun j => g (graphCoordinates f s j)) = graphCoordinates f (fun a => g (s a)) := by
  funext j
  obtain ⟨a,i⟩ := j
  fin_cases i <;> simp [← Polynomial.aeval_algHom_apply g]

private noncomputable def graphDeterminant {V : Type*} (f : Polynomial ℚ)
    (u v w : Witness V) : MvPolynomial V ℚ :=
  let coords := graphCoordinates f MvPolynomial.X
  determinant (u.eval coords) (v.eval coords) (w.eval coords)

private theorem eval_graphDeterminant {V K : Type*} [CommRing K] [Algebra ℚ K]
    (f : Polynomial ℚ) (u v w : Witness V) (t : V → K) :
    MvPolynomial.aeval t (graphDeterminant f u v w) =
      determinant (u.eval (graphCoordinates f t)) (v.eval (graphCoordinates f t))
        (w.eval (graphCoordinates f t)) := by
  let coords : V × Fin 2 → MvPolynomial V ℚ := graphCoordinates f MvPolynomial.X
  change (MvPolynomial.aeval t).toRingHom
    (determinant (u.eval coords) (v.eval coords) (w.eval coords)) = _
  rw [map_determinant, Witness.map_eval, Witness.map_eval, Witness.map_eval]
  have hCoord : (fun j => (MvPolynomial.aeval t).toRingHom (coords j)) = graphCoordinates f t := by
    change (fun j => MvPolynomial.aeval t (coords j)) = _
    simpa only [coords, MvPolynomial.aeval_X] using
      (map_graphCoordinates f (MvPolynomial.aeval t) MvPolynomial.X)
  rw [hCoord]

/-- A collinearity at algebraically independent parameters holds at every
evaluation of the polynomial identity, including in a polynomial ring. -/
theorem graph_specialization {V K : Type*} [CommRing K] [Algebra ℚ K]
    {f : Polynomial ℚ} {s : V → ℝ} (hInd : AlgebraicIndependent ℚ s)
    {u v w : Witness V}
    (h : determinant (u.eval (graphCoordinates f s)) (v.eval (graphCoordinates f s))
      (w.eval (graphCoordinates f s)) = 0) (target : V → K) :
    determinant (u.eval (graphCoordinates f target)) (v.eval (graphCoordinates f target))
      (w.eval (graphCoordinates f target)) = 0 := by
  have hZero : graphDeterminant f u v w = 0 := hInd (by rw [eval_graphDeterminant, h, map_zero])
  rw [← eval_graphDeterminant f u v w target, hZero, map_zero]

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

private theorem exists_nonzero_quadratic_coefficient {f : Polynomial ℚ} (hf : 2 ≤ f.natDegree) :
    ∃ r : ℚ, (Polynomial.taylor r f).coeff 2 ≠ 0 := by
  have hD : Polynomial.hasseDeriv 2 f ≠ 0 := by
    intro he
    have h := congrArg (fun p : Polynomial ℚ => p.coeff (f.natDegree-2)) he
    rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_zero,
      Nat.sub_add_cancel hf, Polynomial.coeff_natDegree] at h
    have hf0 : f ≠ 0 := by intro hz; simp [hz] at hf
    have hChoose : (f.natDegree.choose 2 : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hf).ne'
    exact (mul_ne_zero hChoose (Polynomial.leadingCoeff_ne_zero.mpr hf0)) h
  by_contra! h
  apply hD
  apply Polynomial.zero_of_eval_zero
  intro r
  simpa only [Polynomial.taylor_coeff] using h r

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

/-- A polynomial incidence identity on any nonlinear rational polynomial
graph also holds on the unit parabola. Rescale a formal quadratic jet at a
rational point with nonzero second Taylor coefficient, then evaluate at zero. -/
theorem parabola_of_graph_identity {V : Type*} {f : Polynomial ℚ} (hf : 2 ≤ f.natDegree)
    {u v w : Witness V}
    (h : ∀ target : V → Polynomial ℝ,
      determinant (u.eval (graphCoordinates f target)) (v.eval (graphCoordinates f target))
        (w.eval (graphCoordinates f target)) = 0) (a : V → ℝ) :
    determinant (u.eval (parabolaCoordinates a)) (v.eval (parabolaCoordinates a))
      (w.eval (parabolaCoordinates a)) = 0 := by
  obtain ⟨r, hr⟩ := exists_nonzero_quadratic_coefficient hf
  let g := Polynomial.taylor r f
  let e : Polynomial ℝ := Polynomial.X
  let c (k : ℕ) : Polynomial ℝ := algebraMap ℚ (Polynomial ℝ) (g.coeff k)
  let z (p : V) := e * Polynomial.C (a p)
  let target (p : V) := z p + algebraMap ℚ (Polynomial ℝ) r
  let normalized (j : V × Fin 2) : Polynomial ℝ :=
    if j.2 = 0 then Polynomial.C (a j.1)
    else (Polynomial.C (a j.1))^2 * Polynomial.aeval (z j.1) g.divX.divX
  have hShift (p : V) : Polynomial.aeval (z p) g = Polynomial.aeval (target p) f := by
    simp [g, target, Polynomial.taylor_apply, Polynomial.aeval_def, Polynomial.eval₂_comp]
  have hFrame : graphCoordinates f target = frameCoordinates e
      (algebraMap ℚ (Polynomial ℝ) r) (c 1 * e) (e^2) (c 0) normalized := by
    funext j
    obtain ⟨p,i⟩ := j
    fin_cases i
    · simp [target, frameCoordinates, normalized, z]
    · change Polynomial.aeval (target p) f =
        (c 1 * e) * Polynomial.C (a p) +
          e^2 * ((Polynomial.C (a p))^2 * Polynomial.aeval (z p) g.divX.divX) + c 0
      rw [← hShift, quadratic_decomposition]
      dsimp [z, c]
      ring
  have he : e ≠ 0 := Polynomial.X_ne_zero
  have hIdentity := h target
  rw [hFrame] at hIdentity
  have hNormal := (determinant_frame_iff he (pow_ne_zero 2 he)
    (algebraMap ℚ (Polynomial ℝ) r) (c 1 * e) (c 0) normalized u v w).mp hIdentity
  let ev : Polynomial ℝ →ₐ[ℚ] ℝ := (Polynomial.aeval (0 : ℝ)).restrictScalars ℚ
  let c₂ : ℝ := algebraMap ℚ ℝ (g.coeff 2)
  have he0 : ev e = 0 := Polynomial.aeval_X _
  have hC (d : ℝ) : ev (Polynomial.C d) = d := by
    change Polynomial.aeval (0 : ℝ) (Polynomial.C d) = _
    simp
  have hz0 (p : V) : ev (z p) = 0 := by simp [z, he0]
  have hEv : (fun j => ev.toRingHom (normalized j)) =
      frameCoordinates 1 0 0 c₂ 0 (parabolaCoordinates a) := by
    funext j
    obtain ⟨p,i⟩ := j
    fin_cases i
    · simp [normalized, frameCoordinates, hC]
    · simp [normalized, frameCoordinates, hC, ← Polynomial.aeval_algHom_apply ev, hz0,
        ← Polynomial.coeff_zero_eq_aeval_zero', c₂, Polynomial.coeff_divX, mul_comm]
  have hAfter := congrArg ev.toRingHom hNormal
  rw [map_zero, map_determinant, Witness.map_eval, Witness.map_eval, Witness.map_eval, hEv] at hAfter
  have hc₂ : c₂ ≠ 0 := by
    change (algebraMap ℚ ℝ) (g.coeff 2) ≠ 0
    exact fun h0 => hr ((algebraMap ℚ ℝ).injective (h0.trans (map_zero _).symm))
  exact (determinant_frame_iff one_ne_zero hc₂ 0 0 0 (parabolaCoordinates a) u v w).mp hAfter

#print axioms graph_specialization
#print axioms parabola_of_graph_identity

end Erdos101GenericAnchors
