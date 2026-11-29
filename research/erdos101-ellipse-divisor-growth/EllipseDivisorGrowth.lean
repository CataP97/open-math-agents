import DirectionsByResidue

/-! A bound depending on the form and divisor counts of the gap. -/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos101IntegralEllipses

open Finset
open Erdos101Parabolic (planeEmbedding)

private theorem divisor_count_le {d N : ℕ} (N0 : N≠0) (div : d∣N) :
    d.divisors.card ≤ N.divisors.card := by
  apply card_le_card
  intro x hx
  exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hx).trans div,N0⟩

theorem ellipse_divisor_growth {F : Form} {lo hi : ℤ} {S : Finset IntPoint}
    (a : 0 < F.a) (delta : 0 < F.discriminant) (levels : lo < hi) (fits : OnTwoLevels F lo hi S) :
    let N := (hi-lo).toNat
    (linesWithPointsFor 4 (S.map planeEmbedding : Set ℝ²)).ncard ≤
      2*N.divisors.card^2*(4*N).divisors.card*(2*F.discriminant.toNat)*(basisBox F).card := by
  classical
  let gap := hi-lo
  let N := gap.toNat
  let V := admissibleDirections F gap
  let norm (d : IntPoint) := (F.eval d).toNat
  let M := (4*N).divisors.card*(2*F.discriminant.toNat)*(basisBox F).card
  have gap0 : 0 < gap := sub_pos.mpr levels
  have N0 : 0 < N := by dsimp [N]; omega
  have facts (d : IntPoint) (hd : d∈V) :
      Int.gcd d.1 d.2=1 ∧ 0 < F.eval d ∧ F.eval d∣gap := (mem_filter.mp hd).2
  have normDvd (d : IntPoint) (hd : d∈V) : norm d∣N := by
    obtain ⟨_,positive,dvd⟩ := facts d hd
    apply Int.natCast_dvd_natCast.mp
    change ((F.eval d).toNat:ℤ) ∣ (gap.toNat:ℤ)
    rw [Int.toNat_of_nonneg positive.le,Int.toNat_of_nonneg gap0.le]
    exact dvd
  have all : V.filter (fun d => norm d ∈ N.divisors)=V := by
    apply filter_eq_self.mpr
    intro d hd
    exact Nat.mem_divisors.mpr ⟨normDvd d hd,N0.ne'⟩
  have fiber (m : ℕ) (hm : m∈N.divisors) : (V.filter (fun d => norm d=m)).card ≤ M := by
    have md : m∣N := Nat.dvd_of_mem_divisors hm
    have m0 : (0:ℤ) < m := by exact_mod_cast Nat.pos_of_dvd_of_pos md N0
    have localBound := norm_directions_le_divisors (T:=V.filter (fun d => norm d=m)) a delta m0
      (fun d hd => by
        obtain ⟨here,at_m⟩ := mem_filter.mp hd
        obtain ⟨primitive,pos,_⟩ := facts d here
        refine ⟨primitive,?_⟩
        have eq := congrArg (fun k : ℕ => (k:ℤ)) at_m
        change ((F.eval d).toNat:ℤ)=(m:ℤ) at eq
        rw [Int.toNat_of_nonneg pos.le] at eq
        exact eq)
    have card_bound : (4*m).divisors.card ≤ (4*N).divisors.card :=
      divisor_count_le (by omega : 4*N≠0) (Nat.mul_dvd_mul_left 4 md)
    exact localBound.trans (by
      simpa only [Int.toNat_natCast] using
        Nat.mul_le_mul_right (basisBox F).card (Nat.mul_le_mul_right (2*F.discriminant.toNat) card_bound))
  have vBound : V.card ≤ N.divisors.card*M := by
    rw [←all,←sum_card_fiberwise_eq_card_filter V N.divisors norm]
    calc
      _ ≤ ∑ _m∈N.divisors, M := sum_le_sum fiber
      _ = _ := Finset.sum_const_nat (fun _ _ => rfl)
  have each (d : IntPoint) (hd : d∈V) :
      ((gap/F.eval d).toNat).divisors.card ≤ N.divisors.card := by
    obtain ⟨_,pos,dvd⟩ := facts d hd
    apply divisor_count_le N0.ne'
    apply Int.natCast_dvd_natCast.mp
    change ((gap/F.eval d).toNat:ℤ) ∣ (gap.toNat:ℤ)
    rw [Int.toNat_of_nonneg gap0.le,Int.toNat_of_nonneg (Int.ediv_nonneg gap0.le pos.le)]
    exact ⟨F.eval d,(Int.ediv_mul_cancel dvd).symm⟩
  have weighted : (∑ d∈V, ((gap/F.eval d).toNat).divisors.card) ≤ V.card*N.divisors.card := by
    calc
      _ ≤ ∑ _d∈V, N.divisors.card := sum_le_sum each
      _ = _ := Finset.sum_const_nat (fun _ _ => rfl)
  change _ ≤ 2*N.divisors.card^2*(4*N).divisors.card*(2*F.discriminant.toNat)*(basisBox F).card
  calc
    _ ≤ 2*(∑ d∈V, ((gap/F.eval d).toNat).divisors.card) :=
      four_line_divisor_bound a delta levels fits
    _ ≤ 2*(V.card*N.divisors.card) := Nat.mul_le_mul_left _ weighted
    _ ≤ 2*((N.divisors.card*M)*N.divisors.card) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ vBound)
    _ = _ := by dsimp [M]; ring

end Erdos101IntegralEllipses

#print axioms Erdos101IntegralEllipses.ellipse_divisor_growth
