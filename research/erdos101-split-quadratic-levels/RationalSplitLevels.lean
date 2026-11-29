import SplitLevelCounting

/-! Apply the split bound to every integral form with nonzero square discriminant. -/
open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos101TwoLevelLines

open Finset Erdos101IntegralEllipses
open Erdos101Parabolic (planeEmbedding)
open private divisor_complement from SplitLevelCounting

theorem scaled_split_bound {f : Factors} {F : Form} {m lo hi : ℤ} {S : Finset IntPoint}
    (full : f.det≠0) (scale : m≠0) (evaluation : ∀ p, f.form.eval p=m*F.eval p)
    (low : lo≠0) (high : hi≠0) (levels : lo < hi) (legal : OnTwoLevels F lo hi S) :
    (linesWithPointsFor 4 (S.map planeEmbedding : Set ℝ²)).ncard ≤
      2*orderedFourFactorCount (m.natAbs*(hi-lo).toNat) := by
  by_cases positive : 0 < m
  · have fits : OnTwoLevels f.form (m*lo) (m*hi) S := by
      intro p member
      rw [evaluation]
      rcases legal p member with h | h
      · exact Or.inl (congrArg (m * ·) h)
      · exact Or.inr (congrArg (m * ·) h)
    have bound := split_four_line_bound full (mul_ne_zero scale low) (mul_ne_zero scale high)
      (mul_lt_mul_of_pos_left levels positive) fits
    have gap : (m*hi-m*lo).toNat=m.natAbs*(hi-lo).toNat := by
      have abs : m.toNat=m.natAbs := by
        apply Int.ofNat_inj.mp
        rw [Int.toNat_of_nonneg positive.le,Int.natAbs_of_nonneg positive.le]
      rw [←mul_sub,Int.toNat_mul positive.le (sub_nonneg.mpr levels.le),abs]
    simpa only [gap] using bound
  · have neg : m < 0 := lt_of_le_of_ne (le_of_not_gt positive) scale
    have fits : OnTwoLevels f.form (m*hi) (m*lo) S := by
      intro p member
      rw [evaluation]
      rcases legal p member with h | h
      · exact Or.inr (congrArg (m * ·) h)
      · exact Or.inl (congrArg (m * ·) h)
    have bound := split_four_line_bound full (mul_ne_zero scale high) (mul_ne_zero scale low)
      (mul_lt_mul_of_neg_left levels neg) fits
    have gap : (m*lo-m*hi).toNat=m.natAbs*(hi-lo).toNat := by
      have abs : (-m).toNat=m.natAbs := by
        apply Int.ofNat_inj.mp
        rw [Int.toNat_of_nonneg (neg_nonneg.mpr neg.le),Int.ofNat_natAbs_of_nonpos neg.le]
      rw [show m*lo-m*hi=(-m)*(hi-lo) by ring,
        Int.toNat_mul (neg_nonneg.mpr neg.le) (sub_nonneg.mpr levels.le),abs]
    simpa only [gap] using bound

theorem square_discriminant_four_line_bound {F : Form} {s lo hi : ℤ} {S : Finset IntPoint}
    (s0 : s≠0) (sq : s^2= -F.discriminant) (low : lo≠0) (high : hi≠0)
    (levels : lo < hi) (legal : OnTwoLevels F lo hi S) :
    let scale := if F.a=0 then 1 else (4*F.a).natAbs
    (linesWithPointsFor 4 (S.map planeEmbedding : Set ℝ²)).ncard ≤
      2*orderedFourFactorCount (scale*(hi-lo).toNat) := by
  dsimp only
  by_cases zero : F.a=0
  · have b0 : F.b≠0 := by
      intro bzero
      have ss : s^2=0 := by simpa [Form.discriminant,zero,bzero] using sq
      exact (pow_ne_zero 2 s0) ss
    let f : Factors := ⟨0,1,F.b,F.c⟩
    have full : f.det≠0 := by simpa [f,Factors.det] using b0
    have evaluation (p : IntPoint) : f.form.eval p=1*F.eval p := by
      rw [factor_eval]
      simp only [f,Factors.first,Factors.second,Form.eval,zero,zero_mul,zero_add,one_mul]
      ring
    simpa [zero] using scaled_split_bound full (by decide : (1:ℤ)≠0) evaluation low high levels legal
  · let f : Factors := ⟨2*F.a,F.b+s,2*F.a,F.b-s⟩
    have determinant : f.det= -(4*F.a*s) := by dsimp [f,Factors.det]; ring
    have scale : (4:ℤ)*F.a≠0 := mul_ne_zero (by decide) zero
    have full : f.det≠0 := by
      rw [determinant]
      exact neg_ne_zero.mpr (mul_ne_zero scale s0)
    have evaluation (p : IntPoint) : f.form.eval p=(4*F.a)*F.eval p := by
      rw [factor_eval]
      dsimp [f,Factors.first,Factors.second,Form.eval]
      unfold Form.discriminant at sq
      linear_combination -(p.2^2)*sq
    simpa only [if_neg zero] using scaled_split_bound full scale evaluation low high levels legal

theorem ordered_four_factor_le_divisor_cube {N : ℕ} (nonzero : N≠0) :
    orderedFourFactorCount N ≤ N.divisors.card^3 := by
  let count := N.divisors.card
  have quotient {n a : ℕ} (member : a∈n.divisors) : n/a∣n :=
    Nat.dvd_of_mem_divisors (divisor_complement member).1
  have inner (a : ℕ) (member : a∈N.divisors) :
      ∑ b∈(N/a).divisors, ((N/a)/b).divisors.card ≤ count*count := by
    have dvd := quotient member
    calc
      ∑ b∈(N/a).divisors, ((N/a)/b).divisors.card ≤
          ∑ _∈(N/a).divisors, count := by
        exact sum_le_sum (fun b hm => card_le_card (Nat.divisors_subset_of_dvd nonzero ((quotient hm).trans dvd)))
      _ = (N/a).divisors.card*count := by simp
      _ ≤ count*count := Nat.mul_le_mul_right count (card_le_card (Nat.divisors_subset_of_dvd nonzero dvd))
  calc
    orderedFourFactorCount N ≤ ∑ _∈N.divisors, count*count := sum_le_sum inner
    _ = N.divisors.card^3 := by simp [count]; ring

end Erdos101TwoLevelLines

#print axioms Erdos101TwoLevelLines.scaled_split_bound
#print axioms Erdos101TwoLevelLines.square_discriminant_four_line_bound
#print axioms Erdos101TwoLevelLines.ordered_four_factor_le_divisor_cube
