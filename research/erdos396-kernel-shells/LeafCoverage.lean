import WitnessListMasks

/-! A witness tape may use a small prime or an independently checked exceptional endpoint. -/
namespace Erdos396KernelShell

open Finset Erdos396FirstShell

def endpointTest (primes exceptional : List ℕ) (fuel width endpoint : ℕ) : Bool :=
  decide (endpoint ∈ exceptional) ||
    decide (fastBlocked primes.toFinset fuel width endpoint)

def tapeLeaf (primes exceptional : List ℕ) (fuel width endpoint code : ℕ) : Bool :=
  if code=0 then decide (endpoint ∈ exceptional)
  else testWitness primes fuel width endpoint code

def unpackChunk : ℕ → ℕ → List ℕ
  | 0, _ => []
  | count+1, word => (word%4096) :: unpackChunk count (word/4096)

def unpackTape (chunks : List (ℕ × ℕ)) : List ℕ :=
  chunks.flatMap (fun (count,word) => unpackChunk count word)

theorem tape_leaf_sound (P E : List ℕ) (fuel w n p : ℕ)
    (verified : tapeLeaf P E fuel w n p = true) :
    endpointTest P E fuel w n = true := by
  simp only [endpointTest,Bool.or_eq_true]
  by_cases zero : p=0
  · exact Or.inl (by simpa only [tapeLeaf,if_pos zero] using verified)
  · apply Or.inr
    apply test_witness_sound P fuel w n p
    simpa only [tapeLeaf,if_neg zero] using verified

theorem replay_prefix {P E : List ℕ} {fuel w bits slack n : ℕ} {tape : List ℕ}
    (verified : witnessMasks (tapeLeaf P E fuel w) bits slack n tape = some []) :
    checkMasks (endpointTest P E fuel w) bits slack n = true :=
  witness_masks_sound (fun a p => tape_leaf_sound P E fuel w a p) verified

theorem join_prefix {P E : List ℕ} {fuel w bits slack n : ℕ}
    (keep : checkMasks (endpointTest P E fuel w) bits (slack+1) n = true)
    (clear : checkMasks (endpointTest P E fuel w) bits slack (n-2^bits) = true) :
    checkMasks (endpointTest P E fuel w) (bits+1) (slack+1) n = true := by
  simp only [checkMasks,Bool.and_eq_true]
  exact ⟨keep,clear⟩

theorem bound_from_coverage {P E : List ℕ} {w n slack bits fuel top : ℕ}
    (primes : ∀ p∈P, p.Prime ∧ 2≤p)
    (exceptional : ∀ ⦃u : ℕ⦄, u∈E → ¬u.descFactorial w ∣ u.centralBinom)
    (dimension : bits=demand w+slack) (enough : fuel=bits+1) (endpoint : top=2^bits-1)
    (coverage : checkMasks (endpointTest P E fuel w) bits slack top=true)
    (solves : n.descFactorial w∣n.centralBinom) : 2^bits≤n := by
  subst top
  subst fuel
  subst bits
  by_contra! below
  obtain ⟨H,sub,card,value⟩ := missing_bits (binary_demand_le solves) below
  have verified := check_masks_sound coverage sub card
  rw [← value] at verified
  have size : 2*n<2^(demand w+slack+1) := by
    rw [pow_succ,Nat.mul_comm 2 n]
    exact Nat.mul_lt_mul_of_pos_right below (by decide)
  simp only [endpointTest,Bool.or_eq_true] at verified
  rcases verified with extra | small
  · exact exceptional (of_decide_eq_true extra) solves
  · exact fast_blocker_impossible (fun p hp => primes p (List.mem_toFinset.mp hp)) size
      (of_decide_eq_true small) solves

end Erdos396KernelShell

#print axioms Erdos396KernelShell.tape_leaf_sound
#print axioms Erdos396KernelShell.replay_prefix
#print axioms Erdos396KernelShell.join_prefix
#print axioms Erdos396KernelShell.bound_from_coverage
