import TwoLevelLines

/-! A prime gap between quadratic levels forces a unit direction. -/
open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos101PrimeGap

open Finset Erdos101CurvedStrip Erdos101IntegralEllipses Erdos101TwoLevelLines
open Erdos101Parabolic (planeEmbedding)

theorem prime_gap_direction {F : Form} {lo hi : ℤ} {ell : ℕ}
    {L : AffineSubspace ℝ ℝ²} (prime : ell.Prime) (gap : hi-lo=(ell:ℤ))
    (data : LineData F lo hi L) :
    ((F.eval data.direction).natAbs=1) ∧ data.boundary=1 ∧ data.interior=(ell:ℤ)-1 := by
  let a := (F.eval data.direction).natAbs
  let b := data.boundary.toNat
  let c := data.interior.toNat
  have aPos : 0<a := Int.natAbs_pos.mpr data.directionNonzero
  have bCast : (b:ℤ)=data.boundary := Int.toNat_of_nonneg data.boundaryPos.le
  have cCast : (c:ℤ)=data.interior := Int.toNat_of_nonneg data.interiorPos.le
  have bPos : 0<b := by
    exact_mod_cast (show (0:ℤ)<(b:ℤ) by rw [bCast]; exact data.boundaryPos)
  have cPos : 0<c := by
    exact_mod_cast (show (0:ℤ)<(c:ℤ) by rw [cCast]; exact data.interiorPos)
  have eqZ : (ell:ℤ)=(a:ℤ)*(b:ℤ)*((b:ℤ)+(c:ℤ)) := by
    rw [bCast, cCast]
    exact gap.symm.trans data.gapFormula
  have eq : ell=a*b*(b+c) := by exact_mod_cast eqZ
  have aDiv : a∣ell := ⟨b*(b+c), by simpa only [mul_assoc] using eq⟩
  have aOne : a=1 := by
    rcases (Nat.dvd_prime prime).mp aDiv with one | full
    · exact one
    have pair : 2≤b*(b+c) := by
      have h := Nat.mul_le_mul_right (b+c) (show 1≤b by omega)
      omega
    have lower := Nat.mul_le_mul_left a pair
    rw [← mul_assoc, ← eq] at lower
    omega
  have eqB : ell=b*(b+c) := by simpa only [aOne, one_mul] using eq
  have bDiv : b∣ell := ⟨b+c,eqB⟩
  have bOne : b=1 := by
    rcases (Nat.dvd_prime prime).mp bDiv with one | full
    · exact one
    have lower := Nat.mul_le_mul_left b (show 2≤b+c by omega)
    rw [← eqB] at lower
    omega
  have exactC : c+1=ell := by simpa [bOne, add_comm] using eqB.symm
  have exactCZ : (c:ℤ)+1=(ell:ℤ) := by exact_mod_cast exactC
  exact ⟨aOne, by simpa only [bOne, Nat.cast_one] using bCast.symm, by omega⟩

theorem no_prime_gap_four_line {F : Form} {lo hi : ℤ} {ell : ℕ}
    {S : Finset IntPoint} {L : AffineSubspace ℝ ℝ²}
    (disc : F.discriminant≠0) (low : lo≠0) (high : hi≠0) (levels : lo<hi)
    (prime : ell.Prime) (gap : hi-lo=(ell:ℤ))
    (noUnit : ∀ v, (F.eval v).natAbs≠1)
    (legal : OnTwoLevels F lo hi S) : L∉linesWithPointsFor 4 (S.map planeEmbedding : Set ℝ²) := by
  intro hit
  obtain ⟨data⟩ := line_data disc low high levels legal hit
  exact noUnit data.direction (prime_gap_direction prime gap data).1

end Erdos101PrimeGap

#print axioms Erdos101PrimeGap.prime_gap_direction
#print axioms Erdos101PrimeGap.no_prime_gap_four_line
