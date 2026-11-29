import WitnessListMasks

/-! Reusable joins for kernel certificates split according to high binary digits. -/

namespace Erdos396FirstShell

def prefixTest (P : List ℕ) (fuel w n : ℕ) : Bool :=
  decide (fastBlocked P.toFinset fuel w n)

theorem witness_prefix {P : List ℕ} {fuel w bits slack endpoint : ℕ} {tape : List ℕ}
    (checked : witnessMasks (testWitness P fuel w) bits slack endpoint tape = some []) :
    checkMasks (prefixTest P fuel w) bits slack endpoint = true :=
  witness_masks_sound (test_witness_sound P fuel w) checked

theorem join_prefix {test : ℕ → Bool} {bits slack endpoint : ℕ}
    (keep : checkMasks test bits (slack+1) endpoint = true)
    (clear : checkMasks test bits slack (endpoint-2^bits) = true) :
    checkMasks test (bits+1) (slack+1) endpoint = true := by
  simp only [checkMasks, Bool.and_eq_true]
  exact ⟨keep,clear⟩

theorem bound_from_verified_prefix {P : List ℕ} {w slack bits fuel endpoint n : ℕ}
    (primes : ∀ p∈P, p.Prime ∧ 2 ≤ p)
    (bitCount : demand w+slack=bits)
    (fuelCount : demand w+slack+1=fuel)
    (last : 2^(demand w+slack)-1=endpoint)
    (verified : checkMasks (prefixTest P fuel w) bits slack endpoint = true)
    (factorial : n.descFactorial w ∣ n.centralBinom) : 2^bits ≤ n := by
  let check (t : ℕ×ℕ×ℕ) : Prop := checkMasks (prefixTest P t.1 w) t.2.1 slack t.2.2 = true
  have counts : (demand w+slack+1, demand w+slack, 2^(demand w+slack)-1) =
      (fuel,bits,endpoint) := Prod.ext fuelCount (Prod.ext bitCount last)
  have ready : checkMasks (prefixTest P (demand w+slack+1) w)
      (demand w+slack) slack (2^(demand w+slack)-1) = true :=
    (congrArg check counts).mpr verified
  rw [← bitCount]
  exact bound_from_mask_slack (fun p hp => primes p (List.mem_toFinset.mp hp)) ready factorial

end Erdos396FirstShell

#print axioms Erdos396FirstShell.witness_prefix
#print axioms Erdos396FirstShell.join_prefix
#print axioms Erdos396FirstShell.bound_from_verified_prefix
