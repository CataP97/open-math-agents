import PrimeGap
import Mathlib.Data.Int.ModEq

/-! A local obstruction at five excludes every four-point line at a prime gap. -/
open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos101PrimeGap

open Finset Erdos101IntegralEllipses
open Erdos101Parabolic (planeEmbedding)

private theorem residue_check {a x : ℤ} (lead : a=2 ∨ a=3) (lower : 0≤x) (upper : x<5) :
    (a*x^2)%5≠1 ∧ (a*x^2)%5≠4 := by
  rcases lead with rfl | rfl <;> interval_cases x <;> decide

theorem no_unit_by_mod_five {F : Form}
    (lead : F.a%5=2 ∨ F.a%5=3) (cross : F.b%5=0) (other : F.c%5=0)
    (v : IntPoint) : (F.eval v).natAbs≠1 := by
  intro norm
  have cast : ((F.eval v).natAbs:ℤ)=1 := by exact_mod_cast norm
  have sign : F.eval v=1 ∨ F.eval v= -1 := by
    rcases le_total 0 (F.eval v) with positive | negative
    · rw [Int.natAbs_of_nonneg positive] at cast
      exact Or.inl cast
    · rw [Int.ofNat_natAbs_of_nonpos negative] at cast
      exact Or.inr (by omega)
  have x : v.1 ≡ v.1%5 [ZMOD 5] := by simp [Int.ModEq]
  have a : F.a ≡ F.a%5 [ZMOD 5] := by simp [Int.ModEq]
  have b : F.b ≡ 0 [ZMOD 5] := by simpa [Int.ModEq] using cross
  have c : F.c ≡ 0 [ZMOD 5] := by simpa [Int.ModEq] using other
  have reduced : F.eval v ≡ (F.a%5)*(v.1%5)^2 [ZMOD 5] := by
    simpa only [Form.eval, zero_mul, add_zero] using
      (((a.mul (x.pow 2)).add ((b.mul (Int.ModEq.refl v.1)).mul (Int.ModEq.refl v.2))).add
        (c.mul ((Int.ModEq.refl v.2).pow 2)))
  have blocked := residue_check (x := v.1%5) lead (Int.emod_nonneg _ (by decide))
    (Int.emod_lt_of_pos _ (by decide))
  change F.eval v % 5 = ((F.a%5)*(v.1%5)^2)%5 at reduced
  rcases sign with h | h
  · exact blocked.1 (by simpa [h] using reduced.symm)
  · exact blocked.2 (by simpa [h] using reduced.symm)

theorem no_prime_gap_line_for_three_five {lo hi : ℤ} {ell : ℕ}
    {S : Finset IntPoint} {L : AffineSubspace ℝ ℝ²}
    (low : lo≠0) (high : hi≠0) (levels : lo<hi)
    (prime : ell.Prime) (gap : hi-lo=(ell:ℤ))
    (legal : OnTwoLevels ⟨3,0,-5⟩ lo hi S) :
    L∉linesWithPointsFor 4 (S.map planeEmbedding : Set ℝ²) := by
  apply no_prime_gap_four_line (F := ⟨3,0,-5⟩) (by decide) low high levels prime gap ?_ legal
  exact no_unit_by_mod_five (by decide) (by decide) (by decide)

theorem no_gap_two_with_even_cross {F : Form} {lo hi : ℤ}
    {S : Finset IntPoint} {L : AffineSubspace ℝ ℝ²}
    (disc : F.discriminant≠0) (low : lo≠0) (high : hi≠0) (levels : lo<hi)
    (gap : hi-lo=2) (cross : Even F.b) (legal : OnTwoLevels F lo hi S) :
    L∉linesWithPointsFor 4 (S.map planeEmbedding : Set ℝ²) := by
  intro rich
  obtain ⟨data⟩ := Erdos101TwoLevelLines.line_data disc low high levels legal rich
  obtain ⟨abs, boundary, interior⟩ := prime_gap_direction (ell := 2) Nat.prime_two gap data
  let m := F.eval data.direction
  have norm : (m.natAbs:ℤ)=1 := by exact_mod_cast abs
  have mSq : m^2=1 := by
    rcases le_total 0 m with positive | negative
    · rw [Int.natAbs_of_nonneg positive] at norm
      rw [norm]
      norm_num
    · rw [Int.ofNat_natAbs_of_nonpos negative] at norm
      rw [show m=(-1:ℤ) by omega]
      norm_num
  have discFour : (4:ℤ)∣F.discriminant := by
    obtain ⟨k, eq⟩ := cross
    refine ⟨F.a*F.c-k^2, ?_⟩
    rw [Form.discriminant, eq]
    ring
  have product := dvd_mul_of_dvd_left discFour ((determinant data.base data.direction)^2)
  have raw := data.offsetFormula
  change _ = 4*m*Erdos101TwoLevelLines.outerLevel F lo hi data.direction-
    m^2*(2*data.boundary+data.interior)^2 at raw
  rw [boundary, interior, mSq] at raw
  have offset : F.discriminant*(determinant data.base data.direction)^2 =
      4*(m*Erdos101TwoLevelLines.outerLevel F lo hi data.direction)-9 := by
    convert raw using 1
    ring
  rw [offset] at product
  omega

end Erdos101PrimeGap

#print axioms Erdos101PrimeGap.no_unit_by_mod_five
#print axioms Erdos101PrimeGap.no_prime_gap_line_for_three_five
#print axioms Erdos101PrimeGap.no_gap_two_with_even_cross
