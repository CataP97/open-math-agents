import PrimeGap

/-! Four-point lines on the two integral levels of the Pell form. -/
open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos101PellLines

open Finset Erdos101CurvedStrip Erdos101IntegralEllipses Erdos101TwoLevelLines
open Erdos101Parabolic (planePoint planeEmbedding)

def pellForm : Form := ⟨1, 0, -2⟩

noncomputable def pellLine (v : IntPoint) : AffineSubspace ℝ ℝ² :=
  affineSpan ℝ {planePoint (0,0), planePoint v}

theorem pell_line_run_eq (v : IntPoint) :
    pellLine v=affineSpan ℝ {planePoint (0,0), planePoint (latticeRun (0,0) v 1)} := by
  have run : latticeRun (0,0) v 1=v := by
    apply Prod.ext <;> simp [latticeRun]
  simp only [pellLine, run]

theorem pell_direction_and_offset {L : AffineSubspace ℝ ℝ²} (data : LineData pellForm 1 4 L) :
    pellForm.eval data.direction=1 ∧ determinant data.base data.direction=0 := by
  obtain ⟨normNat, boundary, interior⟩ :=
    Erdos101PrimeGap.prime_gap_direction (ell := 3) Nat.prime_three (by decide) data
  have norm : ((pellForm.eval data.direction).natAbs:ℤ)=1 := by exact_mod_cast normNat
  have offset := data.offsetFormula
  rw [show pellForm.discriminant=(-8 : ℤ) by decide, boundary, interior, outerLevel] at offset
  by_cases positive : 0<pellForm.eval data.direction
  · rw [Int.natAbs_of_nonneg positive.le] at norm
    rw [if_pos positive, norm] at offset
    have eq : (-8 : ℤ)*(determinant data.base data.direction)^2=0 := by
      convert offset using 1
      norm_num
    exact ⟨norm, sq_eq_zero_iff.mp ((mul_eq_zero.mp eq).resolve_left (by decide))⟩
  · rw [Int.ofNat_natAbs_of_nonpos (le_of_not_gt positive)] at norm
    have negative : pellForm.eval data.direction=(-1 : ℤ) := by omega
    rw [if_neg positive, negative] at offset
    norm_num at offset
    omega

theorem rich_line_has_pell_direction {S : Finset IntPoint} {L : AffineSubspace ℝ ℝ²}
    (legal : OnTwoLevels pellForm 1 4 S)
    (rich : L∈linesWithPointsFor 4 (S.map planeEmbedding : Set ℝ²)) :
    ∃ v : IntPoint, pellForm.eval v=1 ∧ L=pellLine v := by
  obtain ⟨data⟩ := line_data (F := pellForm) (lo := 1) (hi := 4)
    (by decide) (by decide) (by decide) (by decide) legal rich
  obtain ⟨norm, offset⟩ := pell_direction_and_offset data
  refine ⟨data.direction, norm, data.represents.trans ?_⟩
  rw [pell_line_run_eq]
  apply span_eq_of_direction_offset (by decide : (1 : ℤ)≠0) data.scaleNonzero data.bezout
  rw [offset]
  simp [determinant]

end Erdos101PellLines

#print axioms Erdos101PellLines.pell_direction_and_offset
#print axioms Erdos101PellLines.rich_line_has_pell_direction
