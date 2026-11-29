import UniformWindow

/-! Count threshold crossings of prime-power remainders along a progression. -/

namespace Erdos396Strided

open Finset Erdos396PrefixInterval

def floorProgression (q first stride count : ℕ) : ℕ :=
  ∑ i∈range count, (first+stride*i)/q

def thresholdHits (q first stride count threshold : ℕ) : ℕ :=
  floorProgression q (first+(q-threshold)) stride count-floorProgression q first stride count

theorem quotient_bump {q x t : ℕ} (positive : 0 < q) (bound : t ≤ q) :
    (x+(q-t))/q = x/q+(if t ≤ x%q then 1 else 0) := by
  by_cases zero : t=0
  · subst t
    rw [Nat.sub_zero,if_pos (Nat.zero_le _),Nat.add_div positive,
      Nat.div_self positive,Nat.mod_self]
    simp [not_le_of_gt (Nat.mod_lt x positive)]
  · have upper : q-t < q := by omega
    rw [Nat.add_div positive,Nat.div_eq_of_lt upper,Nat.mod_eq_of_lt upper,Nat.add_zero]
    split_ifs <;> omega

theorem threshold_hits_eq_count {q first stride count threshold : ℕ}
    (positive : 0 < q) (bound : threshold ≤ q) :
    thresholdHits q first stride count threshold =
      ∑ i∈range count, if threshold ≤ (first+stride*i)%q then 1 else 0 := by
  have shifted : floorProgression q (first+(q-threshold)) stride count =
      floorProgression q first stride count +
        ∑ i∈range count, if threshold ≤ (first+stride*i)%q then 1 else 0 := by
    unfold floorProgression
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [show first+(q-threshold)+stride*i=first+stride*i+(q-threshold) by omega]
    exact quotient_bump positive bound
  unfold thresholdHits
  rw [shifted]
  omega

theorem threshold_hits_positive {q first stride count threshold : ℕ}
    (positive : 0 < q) (bound : threshold ≤ q) :
    0 < thresholdHits q first stride count threshold ↔
      ∃ i∈range count, threshold ≤ (first+stride*i)%q := by
  rw [threshold_hits_eq_count positive bound]
  constructor
  · intro positiveSum
    by_contra no
    push Not at no
    have zero : (∑ i∈range count, if threshold ≤ (first+stride*i)%q then 1 else 0)=0 := by
      apply sum_eq_zero
      intro i hi
      exact if_neg (not_le_of_gt (no i hi))
    omega
  · rintro ⟨i,hi,hit⟩
    have bounded := single_le_sum
      (f:=fun j : ℕ => if threshold ≤ (first+stride*j)%q then (1:ℕ) else 0)
      (fun _ _ => Nat.zero_le _) hi
    rw [if_pos hit] at bounded
    omega

def stepBound (q w first stride count : ℕ) : ℤ :=
  ((w/q : ℕ):ℤ)+
    (if thresholdHits q first stride count (w%q)=0 then 1 else 0)-
    (if 0 < thresholdHits q first stride count ((q+1)/2) then 1 else 0)

theorem strided_step_lower {q w first stride count i : ℕ} (positive : 0 < q)
    (fit : w ≤ first) (member : i < count) :
    stepBound q w first stride count ≤ scaleDeficit q w (first+stride*i) := by
  let n := first+stride*i
  have hFit : w ≤ n := fit.trans (Nat.le_add_right _ _)
  have rBound := (Nat.mod_lt w positive).le
  have halfBound : (q+1)/2 ≤ q := by omega
  have borrow : thresholdHits q first stride count (w%q)=0 → n%q < w%q := by
    intro zero
    by_contra! h
    have nonzero := (threshold_hits_positive positive rBound).mpr ⟨i,mem_range.mpr member,h⟩
    omega
  have carry : q ≤ 2*(n%q) → 0 < thresholdHits q first stride count ((q+1)/2) := by
    intro h
    exact (threshold_hits_positive positive halfBound).mpr ⟨i,mem_range.mpr member,
      (show (q+1)/2 ≤ n%q by omega)⟩
  rw [scale_deficit_eq positive hFit]
  unfold stepBound scaleContribution
  change (_ : ℤ) ≤ ((w/q : ℕ):ℤ)+(if n%q < w%q then 1 else 0)-(if q ≤ 2*(n%q) then 1 else 0)
  split_ifs <;> omega

def stridedDeficit (p w first stride count fuel : ℕ) : ℤ :=
  ∑ j∈Ico 1 fuel, stepBound (p^j) w first stride count

theorem strided_interval_excluded {p w first stride count fuel : ℕ} (prime : p.Prime)
    (fit : w ≤ first) (positive : 0 < fuel) (top : 2*(first+stride*(count-1)) < p^fuel)
    (strict : 0 < stridedDeficit p w first stride count fuel) :
    ∀ i, i < count →
      ¬ (first+stride*i).descFactorial w ∣ (first+stride*i).centralBinom := by
  intro i member
  have bound : i ≤ count-1 := by omega
  have hTop : first+stride*i ≤ first+stride*(count-1) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _
  have b : stridedDeficit p w first stride count fuel ≤ sumDeficit p w (first+stride*i) fuel :=
    sum_le_sum (fun j _ => strided_step_lower (pow_pos prime.pos j) fit member)
  exact positive_deficit_excluded prime (fit.trans (Nat.le_add_right _ _)) positive
    (by omega) (strict.trans_le b)

end Erdos396Strided

#print axioms Erdos396Strided.quotient_bump
#print axioms Erdos396Strided.threshold_hits_eq_count
#print axioms Erdos396Strided.threshold_hits_positive
#print axioms Erdos396Strided.strided_step_lower
#print axioms Erdos396Strided.strided_interval_excluded
