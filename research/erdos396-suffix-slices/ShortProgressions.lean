import StrideThreshold
import PrunedBranches

/-! A short strided interval can choose a different prime at each endpoint. -/

namespace Erdos396Strided

open Finset Erdos396PrefixInterval

def jointCheck (P : Finset ℕ) (w first stride count fuel : ℕ) : Prop :=
  ∀ i : Fin count, ∃ p∈P, 0 < sumDeficit p w (first+stride*i.val) fuel

instance decidableJointCheck (P : Finset ℕ) (w first stride count fuel : ℕ) :
    Decidable (jointCheck P w first stride count fuel) := by
  unfold jointCheck
  infer_instance

theorem joint_progression_excluded {P : Finset ℕ} {w first stride count fuel : ℕ}
    (primes : ∀ p∈P, p.Prime) (fit : w ≤ first) (positive : 0 < fuel)
    (top : 2*(first+stride*(count-1))<2^fuel) (cert : jointCheck P w first stride count fuel) :
    ∀ i, i < count → ¬ (first+stride*i).descFactorial w∣(first+stride*i).centralBinom := by
  intro i hi
  obtain ⟨p,hp,proof⟩ := cert ⟨i,hi⟩
  have base : 2^fuel ≤ p^fuel := Nat.pow_le_pow_left (primes p hp).two_le _
  have endBound : first+stride*i ≤ first+stride*(count-1) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  exact positive_deficit_excluded (primes p hp) (fit.trans (Nat.le_add_right _ _)) positive
    (by omega) proof

theorem strided_mask_excluded {w bits slack high stride low count : ℕ}
    (room : removalCap bits slack < count)
    (checked : ∀ i, i < count →
      ¬ (stride*(high-removalCap bits slack)+low+stride*i).descFactorial w∣
        (stride*(high-removalCap bits slack)+low+stride*i).centralBinom) :
    ∀ H : Finset ℕ, H⊆range bits → H.card ≤ slack →
      let n := stride*(high-∑ j∈H, (2:ℕ)^j)+low
      ¬ n.descFactorial w∣n.centralBinom := by
  intro H bounded card
  let h := high-∑ j∈H, (2:ℕ)^j
  let lo := high-removalCap bits slack
  have st : lo ≤ h := Nat.sub_le_sub_left (removal_sum_le bounded card) _
  have en : h ≤ high := Nat.sub_le _ _
  have lt : h-lo < count := by dsimp [lo] at st ⊢; omega
  have eq : stride*lo+low+stride*(h-lo)=stride*h+low := by
    rw [Nat.add_right_comm (stride*lo) low,←Nat.mul_add,Nat.add_comm lo,
      Nat.sub_add_cancel st]
  have proof := checked (h-lo) lt
  change ¬ (stride*lo+low+stride*(h-lo)).descFactorial w∣
    (stride*lo+low+stride*(h-lo)).centralBinom at proof
  rw [eq] at proof
  exact proof

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem width26_strided_minimum :
    stridedDeficit 3 26 532675054 64 25 32 = 1 ∧
      intervalDeficit 3 26 532675054 532676590 32 = 0 := by decide +kernel

theorem width26_mask_example :
    ∀ H : Finset ℕ, H⊆range 5 → H.card ≤ 2 →
      let n := 64*(8323071-∑ j∈H, (2:ℕ)^j)+46
      ¬ n.descFactorial 26∣n.centralBinom := by
  apply strided_mask_excluded (count:=25) (by decide +kernel)
  exact strided_interval_excluded (p:=3) (fuel:=32) (w:=26) (first:=532675054)
    (stride:=64) (count:=25) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rw [width26_strided_minimum.1]; decide +kernel)

theorem width28_strided_minimum :
    stridedDeficit 3 28 2145124143 64 4 32 = 1 ∧
      intervalDeficit 3 28 2145124143 2145124335 32 = 0 := by decide +kernel

theorem width28_mask_example :
    ∀ H : Finset ℕ, H⊆range 2 → H.card ≤ 2 →
      let n := 64*(33517567-∑ j∈H, (2:ℕ)^j)+47
      ¬ n.descFactorial 28∣n.centralBinom := by
  apply strided_mask_excluded (count:=4) (by decide +kernel)
  exact strided_interval_excluded (p:=3) (fuel:=32) (w:=28) (first:=2145124143)
    (stride:=64) (count:=4) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rw [width28_strided_minimum.1]; decide +kernel)

theorem width28_mixed_example :
    ∀ H : Finset ℕ, H⊆range 5 → H.card ≤ 5 →
      let n := 32*(66977791-∑ j∈H, (2:ℕ)^j)+31
      ¬ n.descFactorial 28∣n.centralBinom := by
  apply strided_mask_excluded (count:=32) (by decide +kernel)
  exact joint_progression_excluded (P:={3,5,13}) (w:=28) (first:=2143288351) (stride:=32)
    (count:=32) (fuel:=32) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem width28_requires_mixed_among_six :
    ∀ p∈({2,3,5,7,11,13}:Finset ℕ), ∃ i : Fin 32,
      sumDeficit p 28 (2143288351+32*i.val) 32 ≤ 0 := by decide +kernel

end Erdos396Strided

#print axioms Erdos396Strided.joint_progression_excluded
#print axioms Erdos396Strided.strided_mask_excluded
#print axioms Erdos396Strided.width26_strided_minimum
#print axioms Erdos396Strided.width26_mask_example
#print axioms Erdos396Strided.width28_strided_minimum
#print axioms Erdos396Strided.width28_mask_example
#print axioms Erdos396Strided.width28_mixed_example
#print axioms Erdos396Strided.width28_requires_mixed_among_six
