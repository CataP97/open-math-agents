import Erdos101AnchorCodes

/-! Finite specialization of the four-match test to points on a parabola. -/

namespace Erdos101GenericAnchors

open Finset

def parabolaCoordinates {V K : Type*} [CommRing K] (parameter : V → K)
    (z : V × Fin 2) : K :=
  if z.2 = 0 then parameter z.1 else (parameter z.1)^2

@[simp] theorem parabolaCoordinates_zero {V K : Type*} [CommRing K] (parameter : V → K) (a : V) :
    parabolaCoordinates parameter (a, 0) = parameter a := by
  simp [parabolaCoordinates]

@[simp] theorem parabolaCoordinates_one {V K : Type*} [CommRing K] (parameter : V → K) (a : V) :
    parabolaCoordinates parameter (a, 1) = (parameter a)^2 := by
  simp [parabolaCoordinates]

def parabolaSampleParameters : Fin 5 → ℤ := ![0,1,2,4,7]

def parabolaSampleCoordinates : Fin 5 × Fin 2 → ℤ :=
  parabolaCoordinates parabolaSampleParameters

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
/-- The integer points at parameters 0, 1, 2, 4 and 7 suffice for every
compatible family of four matchings on five parabola points. -/
theorem four_parabola_matchings_certificate :
    ∀ codes ∈ (univ : Finset (Fin 15)).powersetCard 4,
      (codes.biUnion fun r => (matchingWitness r).secants).card = 8 →
      ∃ i ∈ codes, ∃ j ∈ codes, ∃ k ∈ codes,
        determinant ((matchingWitness i).eval parabolaSampleCoordinates)
          ((matchingWitness j).eval parabolaSampleCoordinates)
          ((matchingWitness k).eval parabolaSampleCoordinates) ≠ 0 := by
  decide +kernel

#print axioms four_parabola_matchings_certificate

end Erdos101GenericAnchors

