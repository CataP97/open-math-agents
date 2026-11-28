import Mathlib
import FormalConjecturesForMathlib.Geometry.«2d»

/-!
# Certificates for the algebraically generic anchor case of Erdős 101

The polynomial specialization lemmas check the unique-coordinate variation
used in the geometric proof. The finite lemmas check the support bound
and the two residual types of patterns.
-/

namespace Erdos101GenericAnchors

abbrev Homogeneous (K : Type*) := K × K × K

def liftPoint {K : Type*} [One K] (x y : K) : Homogeneous K := (x, y, 1)

def cross {K : Type*} [CommRing K] (x y : Homogeneous K) : Homogeneous K :=
  (x.2.1 * y.2.2 - x.2.2 * y.2.1,
    x.2.2 * y.1 - x.1 * y.2.2,
    x.1 * y.2.1 - x.2.1 * y.1)

def determinant {K : Type*} [CommRing K] (x y z : Homogeneous K) : K :=
  let ℓ := cross x y
  ℓ.1 * z.1 + ℓ.2.1 * z.2.1 + ℓ.2.2 * z.2.2

def meet {K : Type*} [CommRing K] (a b c d : Homogeneous K) : Homogeneous K :=
  cross (cross a b) (cross c d)

def mapPoint {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (p : Homogeneous K) : Homogeneous L :=
  (f p.1, f p.2.1, f p.2.2)

@[simp] theorem map_liftPoint {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (x y : K) : mapPoint f (liftPoint x y) = liftPoint (f x) (f y) := by
  simp [mapPoint, liftPoint]

@[simp] theorem map_cross {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (x y : Homogeneous K) :
    mapPoint f (cross x y) = cross (mapPoint f x) (mapPoint f y) := by
  simp [mapPoint, cross]

@[simp] theorem map_meet {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (a b c d : Homogeneous K) :
    mapPoint f (meet a b c d) = meet (mapPoint f a) (mapPoint f b) (mapPoint f c) (mapPoint f d) := by
  simp [meet]

@[simp] theorem map_determinant {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (a b c : Homogeneous K) :
    f (determinant a b c) = determinant (mapPoint f a) (mapPoint f b) (mapPoint f c) := by
  simp [determinant, cross, mapPoint]

inductive Witness (V : Type*)
  | anchor (a : V)
  | intersection (a b c d : V)

def Witness.support {V : Type*} [DecidableEq V] : Witness V → Finset V
  | .anchor a => {a}
  | .intersection a b c d => {a, b, c, d}

def anchorPoint {V K : Type*} [CommRing K] (v : V × Fin 2 → K) (a : V) : Homogeneous K :=
  liftPoint (v (a, 0)) (v (a, 1))

def Witness.eval {V K : Type*} [CommRing K] (v : V × Fin 2 → K) : Witness V → Homogeneous K
  | .anchor a => anchorPoint v a
  | .intersection a b c d => meet (anchorPoint v a) (anchorPoint v b) (anchorPoint v c) (anchorPoint v d)

private theorem witness_eval_congr {V K : Type*} [DecidableEq V] [CommRing K]
    (w : Witness V) {v v' : V × Fin 2 → K}
    (h : ∀ a ∈ w.support, ∀ i : Fin 2, v (a, i) = v' (a, i)) :
    w.eval v = w.eval v' := by
  cases w with
  | anchor a =>
    simp only [Witness.eval, anchorPoint, h a (by simp [Witness.support]) 0,
      h a (by simp [Witness.support]) 1]
  | intersection a b c d =>
    have hA (i : Fin 2) := h a (by simp [Witness.support]) i
    have hB (i : Fin 2) := h b (by simp [Witness.support]) i
    have hC (i : Fin 2) := h c (by simp [Witness.support]) i
    have hD (i : Fin 2) := h d (by simp [Witness.support]) i
    simp only [Witness.eval, anchorPoint, hA, hB, hC, hD]

private noncomputable def symbolic (V : Type*) : V × Fin 2 → MvPolynomial (V × Fin 2) ℚ :=
  MvPolynomial.X

private theorem symbolic_eval {V : Type*} (v : V × Fin 2 → ℝ) (w : Witness V) :
    mapPoint (MvPolynomial.aeval v).toRingHom (w.eval (symbolic V)) = w.eval v := by
  cases w <;> simp [Witness.eval, anchorPoint, symbolic]

/-- A zero collinearity determinant at independent coordinates is a polynomial
identity and stays zero under every specialization. -/
theorem determinant_zero_under_specialization {V : Type*} {v : V × Fin 2 → ℝ}
    (hInd : AlgebraicIndependent ℚ v) {a b c : Witness V}
    (h : determinant (a.eval v) (b.eval v) (c.eval v) = 0) (v' : V × Fin 2 → ℝ) :
    determinant (a.eval v') (b.eval v') (c.eval v') = 0 := by
  let D := determinant (a.eval (symbolic V)) (b.eval (symbolic V)) (c.eval (symbolic V))
  have hMap (w : V × Fin 2 → ℝ) :
      (MvPolynomial.aeval w) D = determinant (a.eval w) (b.eval w) (c.eval w) := by
    change (MvPolynomial.aeval w).toRingHom D = _
    rw [show D = determinant (a.eval (symbolic V)) (b.eval (symbolic V)) (c.eval (symbolic V)) by rfl,
      map_determinant, symbolic_eval, symbolic_eval, symbolic_eval]
  have hZero : D = 0 := hInd (by rw [hMap, h, map_zero])
  rw [← hMap, hZero, map_zero]

private def vary {V : Type*} [DecidableEq V] {K : Type*}
    (v : V × Fin 2 → K) (a : V) (value : Fin 2 → K) (i : V × Fin 2) : K :=
  if i.1 = a then value i.2 else v i

private theorem unchanged_outside_support {V K : Type*} [DecidableEq V] [CommRing K]
    (v : V × Fin 2 → K) {w : Witness V} {a : V}
    (ha : a ∉ w.support) (xy : Fin 2 → K) : w.eval (vary v a xy) = w.eval v := by
  apply witness_eval_congr w
  intro b hb i
  have hba : b ≠ a := by intro he; subst b; exact ha hb
  simp [vary, hba]

private theorem replace_first_by_third {K : Type*} [CommRing K] (q r b c d : Homogeneous K) :
    determinant q r (meet c b c d) = determinant c b d * determinant q r c := by
  simp [determinant, meet, cross]
  ring

private theorem replace_first_by_fourth {K : Type*} [CommRing K] (q r b c d : Homogeneous K) :
    determinant q r (meet d b c d) = determinant c b d * determinant q r d := by
  simp [determinant, meet, cross]
  ring

/-- If an anchor appears only in the moving intersection of a collinear
triple, the two stationary points are collinear with both endpoints of
the complementary secant. The moving anchor is written first. -/
theorem unique_anchor_forces_complementary_endpoints {V : Type*} [DecidableEq V]
    {v : V × Fin 2 → ℝ} (hInd : AlgebraicIndependent ℚ v)
    {a b c d : V} (hba : b ≠ a) (hca : c ≠ a) (hda : d ≠ a)
    {q r : Witness V} (hq : a ∉ q.support) (hr : a ∉ r.support)
    (hIndependentSecant : determinant (anchorPoint v c) (anchorPoint v b) (anchorPoint v d) ≠ 0)
    (hLine : determinant (q.eval v) (r.eval v) ((Witness.intersection a b c d).eval v) = 0) :
    determinant (q.eval v) (r.eval v) (anchorPoint v c) = 0 ∧
    determinant (q.eval v) (r.eval v) (anchorPoint v d) = 0 := by
  constructor
  · have hSpec := determinant_zero_under_specialization hInd hLine (vary v a (fun i => v (c, i)))
    rw [unchanged_outside_support v hq, unchanged_outside_support v hr] at hSpec
    have h : determinant (q.eval v) (r.eval v)
        (meet (anchorPoint v c) (anchorPoint v b) (anchorPoint v c) (anchorPoint v d)) = 0 := by
      simpa [Witness.eval, anchorPoint, vary, hba, hca, hda] using hSpec
    rw [replace_first_by_third] at h
    exact (mul_eq_zero.mp h).resolve_left hIndependentSecant
  · have hSpec := determinant_zero_under_specialization hInd hLine (vary v a (fun i => v (d, i)))
    rw [unchanged_outside_support v hq, unchanged_outside_support v hr] at hSpec
    have h : determinant (q.eval v) (r.eval v)
        (meet (anchorPoint v d) (anchorPoint v b) (anchorPoint v c) (anchorPoint v d)) = 0 := by
      simpa [Witness.eval, anchorPoint, vary, hba, hca, hda] using hSpec
    rw [replace_first_by_fourth] at h
    exact (mul_eq_zero.mp h).resolve_left hIndependentSecant

/-- An anchor cannot move freely on the line through two stationary points
unless the homogeneous cross product of those points vanishes. -/
theorem unique_free_anchor_forces_cross_zero {V : Type*} [DecidableEq V]
    {v : V × Fin 2 → ℝ} (hInd : AlgebraicIndependent ℚ v) {a : V}
    {q r : Witness V} (hq : a ∉ q.support) (hr : a ∉ r.support)
    (hLine : determinant (q.eval v) (r.eval v) ((Witness.anchor a).eval v) = 0) :
    cross (q.eval v) (r.eval v) = (0, 0, 0) := by
  have hAny (x y : ℝ) : determinant (q.eval v) (r.eval v) (liftPoint x y) = 0 := by
    have h := determinant_zero_under_specialization hInd hLine (vary v a ![x,y])
    rw [unchanged_outside_support v hq, unchanged_outside_support v hr] at h
    simpa [Witness.eval, anchorPoint, vary] using h
  let l := cross (q.eval v) (r.eval v)
  have h₀ : l.2.2 = 0 := by simpa [determinant, l, liftPoint] using hAny 0 0
  have h₁ : l.1 + l.2.2 = 0 := by simpa [determinant, l, liftPoint] using hAny 1 0
  have h₂ : l.2.1 + l.2.2 = 0 := by simpa [determinant, l, liftPoint] using hAny 0 1
  exact Prod.ext (by linear_combination h₁ - h₀) (Prod.ext (by linear_combination h₂ - h₀) h₀)

def affineProjection {K : Type*} [Field K] (p : Homogeneous K) : K × K :=
  (p.1 / p.2.2, p.2.1 / p.2.2)

def affineDeterminant {K : Type*} [Field K] (a b c : K × K) : K :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

theorem normalized_cross_zero {K : Type*} [Field K] {p q : Homogeneous K}
    (hp : p.2.2 ≠ 0) (hq : q.2.2 ≠ 0) (h : cross p q = (0, 0, 0)) :
    affineProjection p = affineProjection q := by
  have hy := congrArg Prod.fst h
  have hx := congrArg (fun p : Homogeneous K => p.2.1) h
  change p.2.1 * q.2.2 - p.2.2 * q.2.1 = 0 at hy
  change p.2.2 * q.1 - p.1 * q.2.2 = 0 at hx
  apply Prod.ext
  · change p.1 / p.2.2 = q.1 / q.2.2
    exact (div_eq_div_iff hp hq).mpr (by linear_combination -hx)
  · change p.2.1 / p.2.2 = q.2.1 / q.2.2
    exact (div_eq_div_iff hp hq).mpr (by linear_combination hy)

theorem normalized_determinant {K : Type*} [Field K] {p q r : Homogeneous K}
    (hp : p.2.2 ≠ 0) (hq : q.2.2 ≠ 0) (hr : r.2.2 ≠ 0) :
    (p.2.2 * q.2.2 * r.2.2) *
      affineDeterminant (affineProjection p) (affineProjection q) (affineProjection r) =
        determinant p q r := by
  simp only [affineDeterminant, affineProjection, determinant, cross]
  field_simp [hp, hq, hr]
  ring

/-- A line through two distinct affine points is unchanged when a second
pair of distinct points is used to specify it. -/
theorem affine_determinant_propagate {K : Type*} [Field K] {p q a b x : K × K}
    (hpq : p ≠ q) (ha : affineDeterminant p q a = 0)
    (hb : affineDeterminant p q b = 0) (hx : affineDeterminant p q x = 0) :
    affineDeterminant a b x = 0 := by
  have hDiff : q.1 - p.1 ≠ 0 ∨ q.2 - p.2 ≠ 0 := by
    by_contra! h
    exact hpq (Prod.ext (sub_eq_zero.mp h.1).symm (sub_eq_zero.mp h.2).symm)
  rcases hDiff with h | h
  · have hProd : (q.1 - p.1) * affineDeterminant a b x = 0 := by
      simp only [affineDeterminant] at ha hb hx ⊢
      linear_combination (b.1 - a.1) * hx - (x.1 - a.1) * hb + (x.1 - b.1) * ha
    exact (mul_eq_zero.mp hProd).resolve_left h
  · have hProd : (q.2 - p.2) * affineDeterminant a b x = 0 := by
      simp only [affineDeterminant] at ha hb hx ⊢
      linear_combination (b.2 - a.2) * hx - (x.2 - a.2) * hb + (x.2 - b.2) * ha
    exact (mul_eq_zero.mp hProd).resolve_left h

private noncomputable def extendSpecialization {V : Type*} {n : ℕ} (f : Fin n ↪ V)
    (small : Fin n × Fin 2 → ℝ) (j : V × Fin 2) : ℝ := by
  classical
  exact if hj : j.1 ∈ Set.range f then small (Classical.choose hj, j.2) else 0

@[simp] private theorem extend_apply {V : Type*} {n : ℕ} (f : Fin n ↪ V)
    (small : Fin n × Fin 2 → ℝ) (i : Fin n) (j : Fin 2) :
    extendSpecialization f small (f i, j) = small (i, j) := by
  classical
  have h : f i ∈ Set.range f := ⟨i, rfl⟩
  have hi : Classical.choose h = i := f.injective (Classical.choose_spec h)
  unfold extendSpecialization
  rw [dif_pos h, hi]

theorem generic_anchors_noncollinear {V : Type*} {v : V × Fin 2 → ℝ}
    (hInd : AlgebraicIndependent ℚ v) (f : Fin 3 ↪ V) :
    determinant (anchorPoint v (f 0)) (anchorPoint v (f 1)) (anchorPoint v (f 2)) ≠ 0 := by
  intro hCol
  have h : determinant ((Witness.anchor (f 0)).eval v) ((Witness.anchor (f 1)).eval v)
      ((Witness.anchor (f 2)).eval v) = 0 := hCol
  let small : Fin 3 × Fin 2 → ℝ := fun (i,j) => ![![0,0], ![1,0], ![0,1]] i j
  have hBad := determinant_zero_under_specialization hInd h (extendSpecialization f small)
  change determinant (anchorPoint (extendSpecialization f small) (f 0))
    (anchorPoint (extendSpecialization f small) (f 1))
    (anchorPoint (extendSpecialization f small) (f 2)) = 0 at hBad
  have ha : anchorPoint (extendSpecialization f small) (f 0) = liftPoint 0 0 := by
    simp only [anchorPoint, extend_apply]
    rfl
  have hb : anchorPoint (extendSpecialization f small) (f 1) = liftPoint 1 0 := by
    simp only [anchorPoint, extend_apply]
    rfl
  have hc : anchorPoint (extendSpecialization f small) (f 2) = liftPoint 0 1 := by
    simp only [anchorPoint, extend_apply]
    rfl
  rw [ha, hb, hc] at hBad
  norm_num [liftPoint, determinant, cross] at hBad

section FiniteWitnesses

open Finset

variable {V : Type*} [DecidableEq V]

/-- If an anchor appears at least three times among four small witnesses,
there are at most five anchors in total. -/
theorem at_most_five_anchors (U : Finset V) (W : Fin 4 → Finset V)
    (hW : ∀ i, (W i).card ≤ 4)
    (hMultiplicity : ∀ a ∈ U, 3 ≤ ((univ : Finset (Fin 4)).filter (fun i => a ∈ W i)).card) :
    U.card ≤ 5 := by
  let R (a : V) (i : Fin 4) := a ∈ W i
  have hLower (a : V) (ha : a ∈ U) : 3 ≤ (univ.bipartiteAbove R a).card :=
    hMultiplicity a ha
  have hUpper (i : Fin 4) (_hi : i ∈ (univ : Finset (Fin 4))) :
      (U.bipartiteBelow R i).card ≤ 4 := by
    apply (card_le_card (t := W i) ?_).trans (hW i)
    intro a ha
    exact (mem_filter.mp ha).2
  have h := Finset.card_nsmul_le_card_nsmul (R := ℕ) (s := U) (t := univ) R hLower hUpper
  simp only [nsmul_eq_mul, card_univ, Fintype.card_fin] at h
  change U.card * 3 ≤ 16 at h
  omega

/-- When all four witnesses use four of five anchors, a common anchor
remains and their omitted labels are pairwise distinct. -/
theorem common_anchor_and_omissions (U : Finset V) (W : Fin 4 → Finset V)
    (hU : U.card = 5) (hW : ∀ i, W i ⊆ U ∧ (W i).card = 4)
    (hMultiplicity : ∀ a ∈ U, 3 ≤ ((univ : Finset (Fin 4)).filter (fun i => a ∈ W i)).card) :
    ∃ a ∈ U, ∃ omission : Fin 4 ↪ V,
      (∀ i, U \ W i = {omission i}) ∧ ∀ i, a ∈ W i := by
  have hOmit (i : Fin 4) : ∃ b : V, U \ W i = {b} := by
    apply card_eq_one.mp
    rw [card_sdiff_of_subset (hW i).1, hU, (hW i).2]
  choose missing hMissing using hOmit
  have hMem (i : Fin 4) : missing i ∈ U ∧ missing i ∉ W i := by
    apply mem_sdiff.mp
    rw [hMissing]
    simp
  have hInj : Function.Injective missing := by
    intro i j hij
    let S := (univ : Finset (Fin 4)).filter fun k => missing i ∉ W k
    have hTotal := card_filter_add_card_filter_not (s := (univ : Finset (Fin 4)))
      (fun k => missing i ∈ W k)
    have hAtLeast := hMultiplicity (missing i) (hMem i).1
    rw [card_univ, Fintype.card_fin] at hTotal
    have hAtMost : S.card ≤ 1 := by change _ + S.card = 4 at hTotal; omega
    exact (card_le_one_iff.mp hAtMost) (mem_filter.mpr ⟨mem_univ i, (hMem i).2⟩)
      (mem_filter.mpr ⟨mem_univ j, hij.symm ▸ (hMem j).2⟩)
  let I := (univ : Finset (Fin 4)).image missing
  have hI : I.card = 4 := by simp [I, card_image_of_injective _ hInj]
  obtain ⟨a, ha⟩ := sdiff_nonempty_of_card_lt_card (show I.card < U.card by omega)
  obtain ⟨haU, haI⟩ := mem_sdiff.mp ha
  refine ⟨a, haU, ⟨missing, hInj⟩, hMissing, fun i => ?_⟩
  by_contra hn
  have h : a ∈ U \ W i := mem_sdiff.mpr ⟨haU, hn⟩
  rw [hMissing] at h
  exact haI (mem_image.mpr ⟨i, mem_univ _, (mem_singleton.mp h).symm⟩)

/-- Four witnesses using two secants each, with no shared secant, need
at least five anchors. Four anchors offer only six unordered pairs. -/
theorem four_disjoint_secant_pairs_need_five (U : Finset V) (L : Fin 4 → Finset (Finset V))
    (hTwo : ∀ i, (L i).card = 2)
    (hIn : ∀ i, L i ⊆ U.powersetCard 2)
    (hDisj : ∀ i j, i ≠ j → Disjoint (L i) (L j)) : 5 ≤ U.card := by
  have hPartition : ((univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint L :=
    fun i _ j _ h => hDisj i j h
  have hCard : ((univ : Finset (Fin 4)).biUnion L).card = 8 := by
    rw [card_biUnion hPartition]
    simp [hTwo]
  have hSub : (univ : Finset (Fin 4)).biUnion L ⊆ U.powersetCard 2 := by
    intro e he
    obtain ⟨i, -, hi⟩ := mem_biUnion.mp he
    exact hIn i hi
  have hBig := card_le_card hSub
  rw [hCard, card_powersetCard] at hBig
  by_contra! hSmall
  have h : U.card.choose 2 ≤ (4 : ℕ).choose 2 := Nat.choose_le_choose 2 (by omega)
  have hSix : (4 : ℕ).choose 2 = 6 := by decide
  omega

end FiniteWitnesses

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
/-- A derangement of four labels either has a two-cycle or is a four-cycle. -/
theorem derangement_has_two_cycle_or_four_cycle :
    ∀ f : Fin 4 → Fin 4, Function.Injective f → (∀ i, f i ≠ i) →
      (∃ i, f (f i) = i) ∨
        (∃ i, f (f (f (f i))) = i ∧
          ({i, f i, f (f i), f (f (f i))} : Finset (Fin 4)).card = 4) := by
  unfold Function.Injective
  decide

/-- An exact specialization in which the first three points of the
four-cycle pencil pattern are noncollinear. -/
theorem four_cycle_noncollinear_specialization :
    let o := liftPoint (0 : ℤ) 0
    let a := liftPoint (1 : ℤ) 0
    let b := liftPoint (0 : ℤ) 1
    let c := liftPoint (1 : ℤ) 2
    let d := liftPoint (2 : ℤ) (-2)
    determinant (meet o a c d) (meet o b a d) (meet o c a b) ≠ 0 := by
  decide

/-- An algebraically independent placement of the five labels cannot make
the cycle-pattern intersections collinear. -/
theorem generic_four_cycle_noncollinear {V : Type*} {v : V × Fin 2 → ℝ}
    (hInd : AlgebraicIndependent ℚ v) (f : Fin 5 ↪ V) :
    determinant
      ((Witness.intersection (f 0) (f 1) (f 3) (f 4)).eval v)
      ((Witness.intersection (f 0) (f 2) (f 1) (f 4)).eval v)
      ((Witness.intersection (f 0) (f 3) (f 1) (f 2)).eval v) ≠ 0 := by
  intro h
  let small : Fin 5 × Fin 2 → ℝ :=
    fun (i,j) => ![![0,0], ![1,0], ![0,1], ![1,2], ![2,-2]] i j
  have hBad := determinant_zero_under_specialization hInd h (extendSpecialization f small)
  simp only [Witness.eval] at hBad
  have ha : anchorPoint (extendSpecialization f small) (f 0) = liftPoint 0 0 := by
    simp only [anchorPoint, extend_apply]
    rfl
  have hb : anchorPoint (extendSpecialization f small) (f 1) = liftPoint 1 0 := by
    simp only [anchorPoint, extend_apply]
    rfl
  have hc : anchorPoint (extendSpecialization f small) (f 2) = liftPoint 0 1 := by
    simp only [anchorPoint, extend_apply]
    rfl
  have hd : anchorPoint (extendSpecialization f small) (f 3) = liftPoint 1 2 := by
    simp only [anchorPoint, extend_apply]
    rfl
  have he : anchorPoint (extendSpecialization f small) (f 4) = liftPoint 2 (-2) := by
    simp only [anchorPoint, extend_apply]
    rfl
  rw [ha, hb, hc, hd, he] at hBad
  norm_num [liftPoint, determinant, cross, meet] at hBad

open EuclideanGeometry in
/-- If every four-point line is an anchor secant, count it by an unordered
pair of anchors. -/
theorem count_of_anchor_secants (T B : Finset ℝ²)
    (hSecant : ∀ ℓ ∈ linesWithPointsFor 4 (T : Set ℝ²),
      ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ ℓ = line[ℝ,a,b]) :
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ B.card.choose 2 := by
  classical
  let src := B.powersetCard 2
  let spanPair (p : Finset ℝ²) := affineSpan ℝ (p : Set ℝ²)
  let dst := src.image spanPair
  have hIn : linesWithPointsFor 4 (T : Set ℝ²) ⊆ (dst : Set (AffineSubspace ℝ ℝ²)) := by
    intro ℓ hℓ
    obtain ⟨a, ha, b, hb, hab, hLine⟩ := hSecant ℓ hℓ
    change ℓ ∈ dst
    refine Finset.mem_image.mpr ⟨{a, b}, ?_, ?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb),
        Finset.card_pair hab⟩
    · rw [hLine]
      simp [spanPair, Finset.coe_insert, Finset.coe_singleton]
  calc
    _ ≤ (dst : Set (AffineSubspace ℝ ℝ²)).ncard :=
      Set.ncard_le_ncard hIn (Finset.finite_toSet dst)
    _ = dst.card := Set.ncard_coe_finset dst
    _ ≤ src.card := Finset.card_image_le
    _ = _ := Finset.card_powersetCard 2 B

#print axioms count_of_anchor_secants
#print axioms normalized_cross_zero
#print axioms normalized_determinant
#print axioms affine_determinant_propagate
#print axioms generic_anchors_noncollinear
#print axioms generic_four_cycle_noncollinear
#print axioms determinant_zero_under_specialization
#print axioms unique_anchor_forces_complementary_endpoints
#print axioms unique_free_anchor_forces_cross_zero
#print axioms at_most_five_anchors
#print axioms common_anchor_and_omissions
#print axioms four_disjoint_secant_pairs_need_five
#print axioms derangement_has_two_cycle_or_four_cycle
#print axioms four_cycle_noncollinear_specialization

end Erdos101GenericAnchors
