import WitnessListMasks
import LucasCheck
import Mathlib.Tactic.NormNum.Prime

/-! Shared arithmetic and the two large-prime certificates for width 24. -/

namespace Erdos396FirstShell

private theorem isPrime2 : Nat.Prime 2 := by norm_num
private theorem isPrime17 : Nat.Prime 17 := by norm_num
private theorem isPrime1327 : Nat.Prime 1327 := by norm_num
private theorem isPrime180473 : Nat.Prime 180473 := by
  refine Erdos396Eighteen.check_prime 180473 3 18 [(2, 3), (17, 1), (1327, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime17
    · exact isPrime1327
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime3 : Nat.Prime 3 := by norm_num
private theorem isPrime11 : Nat.Prime 11 := by norm_num
private theorem isPrime1201 : Nat.Prime 1201 := by norm_num
private theorem isPrime26423 : Nat.Prime 26423 := by
  refine Erdos396Eighteen.check_prime 26423 5 15 [(2, 1), (11, 1), (1201, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime11
    · exact isPrime1201
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime5390293 : Nat.Prime 5390293 := by
  refine Erdos396Eighteen.check_prime 5390293 5 23 [(2, 2), (3, 1), (17, 1), (26423, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime17
    · exact isPrime26423
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime21561173 : Nat.Prime 21561173 := by
  refine Erdos396Eighteen.check_prime 21561173 2 25 [(2, 2), (5390293, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime5390293
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private def width24Small : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 233, 239, 269, 271, 277, 281, 283, 311, 313, 317, 331, 373, 379, 383, 397, 401, 523, 541, 547, 571, 577, 619, 643, 661, 691, 757, 761, 859, 907, 929, 937, 1031, 1063, 1123, 1229, 1231, 1259, 1319, 1531, 1657, 3631]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem width24SmallPrime : ∀ p ∈ width24Small, p.Prime ∧ 2 ≤ p := by
  decide +kernel

def width24Primes : List ℕ := width24Small ++ [180473, 21561173]

theorem width24Primes_certified : ∀ p ∈ width24Primes, p.Prime ∧ 2 ≤ p := by
  intro p hp
  simp only [width24Primes, List.mem_append] at hp
  rcases hp with h | h
  · exact width24SmallPrime p h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨isPrime180473, by decide⟩
    · exact ⟨isPrime21561173, by decide⟩

def width24Test (n : ℕ) : Bool := decide (fastBlocked width24Primes.toFinset 27 24 n)

theorem width24_tape_sound {b s n : ℕ} {tape : List ℕ}
    (checked : witnessMasks (testWitness width24Primes 27 24) b s n tape = some []) :
    checkMasks width24Test b s n = true :=
  witness_masks_sound (test_witness_sound width24Primes 27 24) checked

theorem width24_combine {b s n : ℕ}
    (keep : checkMasks width24Test b (s+1) n = true)
    (clear : checkMasks width24Test b s (n-2^b) = true) :
    checkMasks width24Test (b+1) (s+1) n = true := by
  simp only [checkMasks, Bool.and_eq_true]
  exact ⟨keep, clear⟩

end Erdos396FirstShell

#print axioms Erdos396FirstShell.width24Primes_certified
#print axioms Erdos396FirstShell.width24_tape_sound
#print axioms Erdos396FirstShell.width24_combine
