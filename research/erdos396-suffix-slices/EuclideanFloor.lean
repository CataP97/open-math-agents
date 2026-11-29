import FloorRotation

/-! A Euclidean evaluator for progression floor sums. -/

namespace Erdos396Strided

open Finset

def euclideanFloor (q first stride count : ℕ) : ℕ :=
  if _positive : 0 < q then
    let a := stride%q
    let b := first%q
    let contribution := (stride/q)*(count*(count-1)/2)+(first/q)*count
    if a=0 then contribution
    else
      let endpoint := a*count+b
      contribution+euclideanFloor a (endpoint%q) q (endpoint/q)
  else 0
termination_by q
decreasing_by exact Nat.mod_lt _ _positive

theorem euclidean_floor_correct (q first stride count : ℕ) :
    euclideanFloor q first stride count=floorProgression q first stride count := by
  induction q using Nat.strong_induction_on generalizing first stride count with
  | _ q ih =>
    by_cases qpos : 0 < q
    · rw [euclideanFloor]
      simp only [qpos,dif_pos]
      rw [floor_normalize qpos,Finset.sum_range_id]
      by_cases zero : stride%q=0
      · rw [if_pos zero,zero]
        have vanish : floorProgression q (first%q) 0 count=0 := by
          simp [floorProgression,Nat.div_eq_of_lt (Nat.mod_lt _ qpos)]
        rw [vanish,Nat.add_zero]
      · rw [if_neg zero, floor_rotate (Nat.pos_of_ne_zero zero) qpos (Nat.mod_lt _ qpos)]
        rw [ih _ (Nat.mod_lt _ qpos)]
    · have zero : q=0 := by omega
      subst q
      rw [euclideanFloor]
      simp [floorProgression]

def euclideanHits (q first stride count threshold : ℕ) : ℕ :=
  euclideanFloor q (first+(q-threshold)) stride count-euclideanFloor q first stride count

theorem euclidean_hits_correct (q first stride count threshold : ℕ) :
    euclideanHits q first stride count threshold=thresholdHits q first stride count threshold := by
  simp only [euclideanHits,thresholdHits,euclidean_floor_correct]

theorem trillion_term_example :
    euclideanHits 81 2143288351 32 1000000000000 40=506172839508 := by
  decide +kernel

end Erdos396Strided

#print axioms Erdos396Strided.euclidean_floor_correct
#print axioms Erdos396Strided.euclidean_hits_correct

#print axioms Erdos396Strided.trillion_term_example
