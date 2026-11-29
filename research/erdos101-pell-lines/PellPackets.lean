import PellDirections

/-! An integral Pell line has exactly one possible four-point packet. -/
open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos101PellLines

open Finset Erdos101CurvedStrip Erdos101IntegralEllipses
open Erdos101Parabolic (planePoint planeEmbedding)
open private latticeHits mem_latticeHits onAffine_map from RichEllipseLine

private def packetParameters : Finset ℤ := {-2, -1, 1, 2}

def pellPacket (v : IntPoint) : Finset IntPoint :=
  packetParameters.image (latticeRun (0,0) v)

private theorem pell_bezout {v : IntPoint} (norm : pellForm.eval v=1) :
    v.1*v.1+(-2*v.2)*v.2=1 := by
  unfold pellForm Form.eval at norm
  dsimp at norm
  linear_combination norm

private theorem run_norm {v : IntPoint} (norm : pellForm.eval v=1) (t : ℤ) :
    pellForm.eval (latticeRun (0,0) v t)=t^2 := by
  rw [restrict_form, norm]
  simp [poly, Form.linear, Form.eval]

private theorem packet_card {v : IntPoint} (norm : pellForm.eval v=1) : (pellPacket v).card=4 := by
  unfold pellPacket
  rw [card_image_of_injective _ (latticeRun_injective
    (bezout_direction_nonzero (pell_bezout norm)) (0,0))]
  decide

theorem pell_packet_contains_every_mark {v p : IntPoint} (norm : pellForm.eval v=1)
    (level : pellForm.eval p=1 ∨ pellForm.eval p=4) :
    planePoint p∈pellLine v ↔ p∈pellPacket v := by
  rw [pell_line_run_eq]
  constructor
  · intro on
    have repr := latticeRun_of_offset (pell_bezout norm) (collinear_offset on)
    let t := coordinate (0,0) v.1 (-2*v.2) p
    have equal : latticeRun (0,0) v t=p := repr
    rw [← equal, run_norm norm] at level
    have inT : t∈packetParameters := by
      rcases level with one | four
      · have equal : t^2=(1 : ℤ)^2 := by simpa using one
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp equal with e | e <;>
          simp [packetParameters, e]
      · have equal : t^2=(2 : ℤ)^2 := by norm_num at *; exact four
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp equal with e | e <;>
          simp [packetParameters, e]
    exact mem_image.mpr ⟨t, inT, equal⟩
  · intro inPacket
    obtain ⟨t, _, rfl⟩ := mem_image.mp inPacket
    exact latticeRun_member (by decide : (1 : ℤ)≠0) t

private theorem hits_eq_inter {S : Finset IntPoint} {v : IntPoint}
    (legal : OnTwoLevels pellForm 1 4 S) (norm : pellForm.eval v=1) :
    latticeHits S (pellLine v)=S ∩ pellPacket v := by
  ext p
  simp only [mem_latticeHits, mem_inter]
  exact and_congr_right fun inS => pell_packet_contains_every_mark norm (legal p inS)

theorem four_rich_iff_pell_packet {S : Finset IntPoint} {L : AffineSubspace ℝ ℝ²}
    (legal : OnTwoLevels pellForm 1 4 S) :
    L∈linesWithPointsFor 4 (S.map planeEmbedding : Set ℝ²) ↔
      ∃ v : IntPoint, pellForm.eval v=1 ∧ L=pellLine v ∧ pellPacket v⊆S := by
  classical
  constructor
  · intro rich
    obtain ⟨v, norm, rfl⟩ := rich_line_has_pell_direction legal rich
    have count := exact_four rich
    rw [onAffine_map, card_map, hits_eq_inter legal norm] at count
    have inter : S ∩ pellPacket v=pellPacket v := eq_of_subset_of_card_le
      inter_subset_right (by rw [count, packet_card norm])
    refine ⟨v, norm, rfl, ?_⟩
    rw [← inter]
    exact inter_subset_left
  · rintro ⟨v, norm, rfl, inside⟩
    let a := latticeRun (0,0) v (-1)
    let b := latticeRun (0,0) v 1
    have pa : a∈pellPacket v := mem_image.mpr ⟨-1, by decide, rfl⟩
    have pb : b∈pellPacket v := mem_image.mpr ⟨1, by decide, rfl⟩
    have different : planePoint a≠planePoint b := by
      intro eq
      have same := latticeRun_injective (bezout_direction_nonzero (pell_bezout norm)) (0,0)
        (planeEmbedding.injective eq)
      exact (by decide : (-1 : ℤ)≠1) same
    have along (t : ℤ) : planePoint (latticeRun (0,0) v t)∈pellLine v := by
      rw [pell_line_run_eq]
      exact latticeRun_member (by decide : (1 : ℤ)≠0) t
    refine ⟨⟨planePoint a, mem_map.mpr ⟨a, inside pa, rfl⟩,
      planePoint b, mem_map.mpr ⟨b, inside pb, rfl⟩, different,
      affineSpan_pair_eq_of_mem_of_mem_of_ne (along (-1)) (along 1) different⟩, ?_⟩
    rw [← onAffine_ncard, onAffine_map, card_map, hits_eq_inter legal norm,
      inter_eq_right.mpr inside, packet_card norm]

end Erdos101PellLines

#print axioms Erdos101PellLines.pell_packet_contains_every_mark
#print axioms Erdos101PellLines.four_rich_iff_pell_packet
