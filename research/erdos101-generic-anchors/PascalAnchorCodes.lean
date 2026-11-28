import Erdos101ParabolaCodes
import Erdos101SixAnchorCodes
import Mathlib.Tactic.Ring

/-! Pascal configurations among triples of two-secant witnesses. -/

namespace Erdos101GenericAnchors

open Finset

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def pascalWitness {V : Type*} (a : Fin 6 → V) : Fin 3 → Witness V :=
  ![.intersection (a 0) (a 1) (a 3) (a 4),
    .intersection (a 1) (a 2) (a 4) (a 5),
    .intersection (a 2) (a 3) (a 5) (a 0)]

def pascalHexagon : Fin 60 → Fin 6 → Fin 6 :=
  ![![0,1,5,2,3,4], ![0,1,4,2,3,5], ![0,1,5,3,2,4], ![0,1,4,3,2,5], ![0,2,5,1,3,4],
    ![0,2,4,1,3,5], ![0,2,5,3,1,4], ![0,2,4,3,1,5], ![0,3,5,1,2,4], ![0,3,4,1,2,5],
    ![0,3,5,2,1,4], ![0,3,4,2,1,5], ![0,1,5,2,4,3], ![0,1,3,2,4,5], ![0,1,5,4,2,3],
    ![0,1,3,4,2,5], ![0,2,5,1,4,3], ![0,2,3,1,4,5], ![0,2,5,4,1,3], ![0,2,3,4,1,5],
    ![0,3,2,1,5,4], ![0,4,3,1,2,5], ![0,3,1,2,5,4], ![0,4,3,2,1,5], ![0,1,4,2,5,3],
    ![0,1,3,2,5,4], ![0,1,4,5,2,3], ![0,1,3,5,2,4], ![0,2,4,1,5,3], ![0,2,3,1,5,4],
    ![0,2,4,5,1,3], ![0,2,3,5,1,4], ![0,3,2,1,4,5], ![0,4,2,1,3,5], ![0,3,1,2,4,5],
    ![0,4,1,2,3,5], ![0,1,5,3,4,2], ![0,1,2,3,4,5], ![0,1,5,4,3,2], ![0,1,2,4,3,5],
    ![0,2,1,4,5,3], ![0,3,2,4,1,5], ![0,2,1,3,5,4], ![0,4,2,3,1,5], ![0,1,4,3,5,2],
    ![0,1,2,3,5,4], ![0,1,4,5,3,2], ![0,1,2,5,3,4], ![0,2,1,5,4,3], ![0,3,2,5,1,4],
    ![0,2,1,3,4,5], ![0,4,1,3,2,5], ![0,1,3,4,5,2], ![0,1,2,4,5,3], ![0,1,3,5,4,2],
    ![0,1,2,5,4,3], ![0,2,1,5,3,4], ![0,3,1,5,2,4], ![0,2,1,4,3,5], ![0,3,1,4,2,5]]

def pascalCodes : Fin 60 → Fin 3 → Fin 45 :=
  ![![0,41,25], ![0,40,26], ![0,38,28], ![0,37,29], ![1,44,16],
    ![1,43,17], ![1,37,28], ![1,38,29], ![2,43,16], ![2,44,17],
    ![2,40,25], ![2,41,26], ![3,41,22], ![3,39,23], ![3,35,27],
    ![3,34,29], ![4,44,13], ![4,42,14], ![4,34,27], ![4,35,29],
    ![13,42,5], ![5,44,14], ![22,39,5], ![5,41,23], ![6,40,19],
    ![6,39,20], ![6,32,27], ![6,31,28], ![7,43,10], ![7,42,11],
    ![7,31,27], ![7,32,28], ![10,42,8], ![11,43,8], ![19,39,8],
    ![20,40,8], ![9,38,21], ![9,36,23], ![9,35,24], ![9,33,26],
    ![24,33,10], ![10,35,26], ![21,36,11], ![11,38,23], ![12,37,18],
    ![12,36,20], ![12,32,24], ![12,30,25], ![24,30,13], ![13,32,25],
    ![18,36,14], ![20,37,14], ![15,34,18], ![15,33,19], ![15,31,21],
    ![15,30,22], ![21,30,16], ![22,31,16], ![18,33,17], ![19,34,17]]

def pascalSignatures : Finset (Finset (Fin 45)) :=
  (univ : Finset (Fin 60)).image fun h => (univ : Finset (Fin 3)).image (pascalCodes h)

theorem pascal_signature_card : pascalSignatures.card = 60 := by decide +kernel

def CertifiedHexagon (h : Fin 60) : Prop :=
  Function.Injective (pascalHexagon h) ∧ Function.Injective (pascalCodes h) ∧
  ∀ i, (sixMatching (pascalCodes h i)).secants = (pascalWitness (pascalHexagon h) i).secants

instance (h : Fin 60) : Decidable (CertifiedHexagon h) := by
  unfold CertifiedHexagon Function.Injective
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem pascal_hexagon_certified (h : Fin 60) : CertifiedHexagon h := by
  fin_cases h <;> decide +kernel

def parabolaSixParameters : Fin 6 → ℤ := ![0,1,2,4,9,17]

def parabolaSixSample : Fin 6 × Fin 2 → ℤ :=
  parabolaCoordinates parabolaSixParameters

def pascalSampleRow (i : Fin 45) : Prop :=
  ∀ j k : Fin 45, mutuallySupported i j k →
    determinant ((sixMatching i).eval parabolaSixSample) ((sixMatching j).eval parabolaSixSample)
      ((sixMatching k).eval parabolaSixSample) = 0 →
    ∃ h : Fin 60, ∀ z : Fin 3, pascalCodes h z = i ∨ pascalCodes h z = j ∨ pascalCodes h z = k

instance (i : Fin 45) : Decidable (pascalSampleRow i) := by
  unfold pascalSampleRow
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem parabola_sample_classifies (i : Fin 45) : pascalSampleRow i := by
  fin_cases i <;> decide +kernel

private def scalePoint {K : Type*} [CommRing K] (a : K) (v : Homogeneous K) :
    Homogeneous K := (a*v.1,a*v.2.1,a*v.2.2)

private def parabolaLine {K : Type*} [CommRing K] (a b : K) : Homogeneous K :=
  (a+b,-1,-a*b)

private theorem cross_scaled {K : Type*} [CommRing K] (a b : K) (u v : Homogeneous K) :
    cross (scalePoint a u) (scalePoint b v) = scalePoint (a*b) (cross u v) := by
  apply Prod.ext
  · simp [cross,scalePoint]
    ring
  · apply Prod.ext <;> simp [cross,scalePoint] <;> ring

private theorem determinant_scaled {K : Type*} [CommRing K] (a b c : K) (u v w : Homogeneous K) :
    determinant (scalePoint a u) (scalePoint b v) (scalePoint c w) =
      (a*b*c)*determinant u v w := by
  simp [determinant,cross,scalePoint]
  ring

private theorem parabola_join {K : Type*} [CommRing K] (x y : K) :
    cross (liftPoint x (x^2)) (liftPoint y (y^2)) = scalePoint (x-y) (parabolaLine x y) := by
  apply Prod.ext
  · simp [cross,liftPoint,scalePoint,parabolaLine]
    ring
  · apply Prod.ext
    · simp [cross,liftPoint,scalePoint,parabolaLine]
    · simp [cross,liftPoint,scalePoint,parabolaLine]
      ring

private theorem normalized_pascal {K : Type*} [CommRing K] (a b c d e f : K) :
    determinant (cross (parabolaLine a b) (parabolaLine d e))
      (cross (parabolaLine b c) (parabolaLine e f))
      (cross (parabolaLine c d) (parabolaLine f a)) = 0 := by
  simp [determinant,cross,parabolaLine]
  ring

/-- The three opposite-side intersections of a hexagon on the parabola
have zero homogeneous determinant. -/
theorem pascal_parabola_determinant {V K : Type*} [CommRing K] (a : Fin 6 → V) (t : V → K) :
    determinant ((pascalWitness a 0).eval (parabolaCoordinates t))
      ((pascalWitness a 1).eval (parabolaCoordinates t))
      ((pascalWitness a 2).eval (parabolaCoordinates t)) = 0 := by
  let x := t ∘ a
  change determinant
    (meet (liftPoint (x 0) ((x 0)^2)) (liftPoint (x 1) ((x 1)^2))
      (liftPoint (x 3) ((x 3)^2)) (liftPoint (x 4) ((x 4)^2)))
    (meet (liftPoint (x 1) ((x 1)^2)) (liftPoint (x 2) ((x 2)^2))
      (liftPoint (x 4) ((x 4)^2)) (liftPoint (x 5) ((x 5)^2)))
    (meet (liftPoint (x 2) ((x 2)^2)) (liftPoint (x 3) ((x 3)^2))
      (liftPoint (x 5) ((x 5)^2)) (liftPoint (x 0) ((x 0)^2))) = 0
  simp only [meet,parabola_join,cross_scaled,determinant_scaled,normalized_pascal,mul_zero]

#print axioms parabola_sample_classifies
#print axioms pascal_hexagon_certified
#print axioms pascal_signature_card
#print axioms pascal_parabola_determinant

end Erdos101GenericAnchors
