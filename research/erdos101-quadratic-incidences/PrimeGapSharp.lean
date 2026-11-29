import IncidenceKeys

/-! A point can lie on four rich lines when the two levels differ by seven. -/
open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos101QuadraticIncidences

open Finset Erdos101CurvedStrip Erdos101IntegralEllipses
open Erdos101Parabolic (planePoint planeEmbedding)
open private latticeHits mem_latticeHits onAffine_map from RichEllipseLine

private def sample : Finset IntPoint :=
  {(-16,-26),(-14,-23),(-7,5),(-6,4),(-2,-5),(-1,-4),(0,-2),
    (1,-3),(2,-3),(6,10),(7,12),(14,-9),(16,-10)}

private def direction : Fin 4 → IntPoint := ![(2,3),(1,-1),(1,2),(2,-1)]
private def coefficients : Fin 4 → IntPoint := ![(-1,1),(1,0),(1,0),(0,-1)]
private def step : Fin 4 → ℤ := ![-1,1,-1,1]
private def anchor (i : Fin 4) : IntPoint := latticeRun (0,-2) (direction i) (step i)

private noncomputable def sampleLine (i : Fin 4) : AffineSubspace ℝ ℝ² :=
  affineSpan ℝ {planePoint (0,-2),planePoint (anchor i)}

private theorem step_nonzero : ∀ i, step i≠0 := by decide +kernel

private theorem sample_legal : OnTwoLevels ⟨1,1,-1⟩ (-11) (-4) sample := by
  unfold OnTwoLevels
  decide +kernel

private theorem sample_line_eq (i : Fin 4) {p : IntPoint} :
    planePoint p∈sampleLine i ↔ determinant p (direction i)=determinant (0,-2) (direction i) := by
  have checked : ∀ i, (coefficients i).1*(direction i).1+(coefficients i).2*(direction i).2=1 :=
    by decide +kernel
  constructor
  · exact collinear_offset
  · intro equal
    have param := latticeRun_of_offset (checked i) equal
    exact param ▸ latticeRun_member (step_nonzero i) _

private theorem sample_line_injective : Function.Injective sampleLine := by
  intro i j eq
  by_contra different
  have excluded : ∀ i j, i≠j →
      determinant (anchor i) (direction j)≠determinant (0,-2) (direction j) := by
    decide +kernel
  have on : planePoint (anchor i)∈sampleLine i := by
    unfold sampleLine
    apply subset_affineSpan ℝ _
    simp
  exact excluded i j different ((sample_line_eq j).mp (eq ▸ on))

private theorem sample_line_rich (i : Fin 4) :
    sampleLine i∈linesWithPointsFor 4 (sample.map planeEmbedding : Set ℝ²) := by
  classical
  have center : (0,-2)∈sample := by decide +kernel
  have marks : ∀ i, anchor i∈sample := by decide +kernel
  have separate : ∀ i, (0,-2)≠anchor i := by decide +kernel
  have counted : ∀ i, (sample.filter (fun p =>
      determinant p (direction i)=determinant (0,-2) (direction i))).card=4 := by
    decide +kernel
  refine ⟨⟨planePoint (0,-2), mem_map.mpr ⟨(0,-2),center,rfl⟩,
    planePoint (anchor i), mem_map.mpr ⟨anchor i,marks i,rfl⟩,
    fun h => separate i (planeEmbedding.injective h), rfl⟩,?_⟩
  rw [← onAffine_ncard, onAffine_map, card_map]
  have hits : latticeHits sample (sampleLine i)=sample.filter (fun p =>
      determinant p (direction i)=determinant (0,-2) (direction i)) := by
    ext p
    simp only [mem_latticeHits, mem_filter, sample_line_eq i]
  rw [hits]
  exact counted i

theorem sharp_prime_gap_mark :
    ∃ S : Finset IntPoint, ∃ D : Finset (AffineSubspace ℝ ℝ²),
      OnTwoLevels ⟨1,1,-1⟩ (-11) (-4) S ∧ S.card=13 ∧ D.card=4 ∧ (0,-2)∈S ∧
      ∀ L∈D, planePoint (0,-2)∈L ∧ L∈linesWithPointsFor 4 (S.map planeEmbedding : Set ℝ²) := by
  classical
  let D := (univ : Finset (Fin 4)).image sampleLine
  refine ⟨sample,D,sample_legal,by decide +kernel,?_,by decide +kernel,?_⟩
  · change ((univ : Finset (Fin 4)).image sampleLine).card=4
    rw [card_image_of_injective _ sample_line_injective,card_univ,Fintype.card_fin]
  · intro L inD
    obtain ⟨i,_,rfl⟩ := mem_image.mp inD
    refine ⟨?_,sample_line_rich i⟩
    unfold sampleLine
    apply subset_affineSpan ℝ _
    simp

end Erdos101QuadraticIncidences

#print axioms Erdos101QuadraticIncidences.sharp_prime_gap_mark
