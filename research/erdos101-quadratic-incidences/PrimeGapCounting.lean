import IncidenceKeys
import PrimeGap

/-! Prime-gap levels have at most four rich lines through each mark. -/
open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos101QuadraticIncidences

open Finset Erdos101CurvedStrip Erdos101IntegralEllipses Erdos101TwoLevelLines Erdos101PrimeGap
open Erdos101Parabolic (planePoint planeEmbedding)
open private eq_of_same_sign_and_square from IncidenceKeys
open private latticeHits onAffine_map from RichEllipseLine

theorem prime_gap_four_lines_through_mark {F : Form} {lo hi : ℤ} {ell : ℕ}
    {S : Finset IntPoint} {D : Finset (AffineSubspace ℝ ℝ²)} {p : IntPoint}
    (disc : F.discriminant≠0) (low : lo≠0) (high : hi≠0) (levels : lo<hi)
    (prime : ell.Prime) (gap : hi-lo=(ell:ℤ)) (legal : OnTwoLevels F lo hi S) (mark : p∈S)
    (rich : ∀ L∈D, L∈linesWithPointsFor 4 (S.map planeEmbedding : Set ℝ²))
    (on : ∀ L∈D, planePoint p∈L) : D.card≤4 := by
  classical
  have nonzero : F.eval p≠0 := by
    rcases legal p mark with h | h
    · exact h.trans_ne low
    · exact h.trans_ne high
  have existsOriented (L : D) : ∃ c : LineData F lo hi L.val,
      0≤F.linear p c.direction := by
    obtain ⟨c⟩ := line_data disc low high levels legal (rich L.val L.property)
    exact orient_polar c p
  let data (L : D) : LineData F lo hi L.val := Classical.choose (existsOriented L)
  have polar (L : D) : 0≤F.linear p (data L).direction := Classical.choose_spec (existsOriented L)
  let code (L : D) : Bool×Bool :=
    (decide (0≤F.eval (data L).direction),decide (0≤determinant p (data L).direction))
  have unique : Function.Injective code := by
    intro L K same
    let a := data L
    let b := data K
    have signNorm : 0≤F.eval a.direction ↔ 0≤F.eval b.direction :=
      decide_eq_decide.mp (congrArg Prod.fst same)
    have signDet : 0≤determinant p a.direction ↔ 0≤determinant p b.direction :=
      decide_eq_decide.mp (congrArg Prod.snd same)
    obtain ⟨normA,boundaryA,interiorA⟩ := prime_gap_direction prime gap a
    obtain ⟨normB,boundaryB,interiorB⟩ := prime_gap_direction prime gap b
    have squareNorm : (F.eval a.direction)^2=(F.eval b.direction)^2 :=
      Int.natAbs_eq_iff_sq_eq.mp (normA.trans normB.symm)
    have sameNorm := eq_of_same_sign_and_square signNorm squareNorm
    apply Subtype.ext
    exact line_from_mark_profile nonzero disc a b (on L.val L.property) (on K.val K.property)
      (polar L) (polar K) sameNorm (boundaryA.trans boundaryB.symm)
      (interiorA.trans interiorB.symm) signDet
  have capped := Fintype.card_le_of_injective code unique
  simpa using capped

theorem prime_gap_rich_line_count {F : Form} {lo hi : ℤ} {ell : ℕ}
    {S : Finset IntPoint} {D : Finset (AffineSubspace ℝ ℝ²)}
    (disc : F.discriminant≠0) (low : lo≠0) (high : hi≠0) (levels : lo<hi)
    (prime : ell.Prime) (gap : hi-lo=(ell:ℤ)) (legal : OnTwoLevels F lo hi S)
    (rich : ∀ L∈D, L∈linesWithPointsFor 4 (S.map planeEmbedding : Set ℝ²)) :
    D.card≤S.card := by
  classical
  let throughMark (p : IntPoint) := D.filter (fun L => planePoint p∈L)
  have incidence : (∑ L∈D, (latticeHits S L).card)=∑ p∈S, (throughMark p).card := by
    change (∑ L∈D, (S.filter fun p => planePoint p∈L).card)=
      ∑ p∈S, (D.filter fun L => planePoint p∈L).card
    simp only [card_filter]
    exact sum_comm
  have four (L : AffineSubspace ℝ ℝ²) (inD : L∈D) : (latticeHits S L).card=4 := by
    have count := exact_four (rich L inD)
    rw [onAffine_map,card_map] at count
    exact count
  have each (p : IntPoint) (inS : p∈S) : (throughMark p).card≤4 := by
    exact prime_gap_four_lines_through_mark disc low high levels prime gap legal inS
      (fun L h => rich L (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have total := sum_le_sum each
  rw [← incidence, sum_congr rfl four] at total
  have scaled : D.card*4≤S.card*4 := by
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using total
  omega

end Erdos101QuadraticIncidences

#print axioms Erdos101QuadraticIncidences.prime_gap_four_lines_through_mark
#print axioms Erdos101QuadraticIncidences.prime_gap_rich_line_count
