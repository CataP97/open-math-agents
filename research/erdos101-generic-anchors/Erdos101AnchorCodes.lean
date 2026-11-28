import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation

namespace Erdos101GenericAnchors

open Finset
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


def Witness.secants {V : Type*} [DecidableEq V] : Witness V → Finset (Finset V)
  | .anchor _ => ∅
  | .intersection a b c d => {{a,b}, {c,d}}


/- There are fifteen matchings with two unordered disjoint pairs on five labels.
   The smaller endpoint comes first in a pair, and first endpoints are ordered. -/
def matchingLabels : Fin 15 → Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  ![(0,1,2,3), (0,1,2,4), (0,1,3,4), (0,2,1,3), (0,2,1,4),
    (0,2,3,4), (0,3,1,2), (0,3,1,4), (0,3,2,4), (0,4,1,2),
    (0,4,1,3), (0,4,2,3), (1,2,3,4), (1,3,2,4), (1,4,2,3)]

def matchingWitness (r : Fin 15) : Witness (Fin 5) :=
  let (a,b,c,d) := matchingLabels r
  .intersection a b c d

theorem matching_valid :
    ∀ r : Fin 15, let (a,b,c,d) := matchingLabels r
      a ≠ b ∧ c ≠ d ∧ Disjoint ({a,b} : Finset (Fin 5)) {c,d} ∧
        (matchingWitness r).secants.card = 2 := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem matching_cover :
    ∀ a b c d : Fin 5, a ≠ b → c ≠ d → Disjoint ({a,b} : Finset (Fin 5)) {c,d} →
      ∃ r : Fin 15, (matchingWitness r).secants = {{a,b}, {c,d}} := by
  decide

def sampleCoordinates (z : Fin 5 × Fin 2) : ℤ :=
  ![![0,0], ![1,0], ![0,1], ![1,2], ![2,-2]] z.1 z.2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
/-- The fixed integer placement has a noncollinear triple in every family
of four matchings whose eight secants are distinct. -/
theorem four_matchings_certificate :
    ∀ codes ∈ (univ : Finset (Fin 15)).powersetCard 4,
      (codes.biUnion fun r => (matchingWitness r).secants).card = 8 →
      ∃ i ∈ codes, ∃ j ∈ codes, ∃ k ∈ codes,
        determinant ((matchingWitness i).eval sampleCoordinates)
          ((matchingWitness j).eval sampleCoordinates)
          ((matchingWitness k).eval sampleCoordinates) ≠ 0 := by
  decide +kernel





end Erdos101GenericAnchors
