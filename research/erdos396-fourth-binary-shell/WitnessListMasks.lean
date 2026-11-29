import MaskSlack

/-! Use one proposed prime at each leaf and verify it before applying the mask theorem. -/

namespace Erdos396FirstShell

open Finset

def witnessAt (test : ℕ → ℕ → Bool) (n : ℕ) : List ℕ → Option (List ℕ)
  | [] => none
  | p::tail => if test n p then some tail else none

def witnessMasks (test : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, n, tape => witnessAt test n tape
  | _+1, 0, n, tape => witnessAt test n tape
  | bits+1, slack+1, n, tape =>
    (witnessMasks test bits (slack+1) n tape).bind
      (witnessMasks test bits slack (n-2^bits))

private theorem witness_at_sound {test : ℕ → ℕ → Bool} {base : ℕ → Bool}
    (ok : ∀ n p, test n p = true → base n = true) {n : ℕ} {tape tail : List ℕ}
    (ran : witnessAt test n tape = some tail) : base n = true := by
  cases tape with
  | nil => simp [witnessAt] at ran
  | cons p tape =>
    by_cases passed : test n p = true
    · exact ok n p passed
    · simp [witnessAt, passed] at ran

theorem witness_masks_sound {test : ℕ → ℕ → Bool} {base : ℕ → Bool}
    (ok : ∀ n p, test n p = true → base n = true) {bits slack n : ℕ} {tape tail : List ℕ}
    (ran : witnessMasks test bits slack n tape = some tail) :
    checkMasks base bits slack n = true := by
  induction bits generalizing slack n tape tail with
  | zero =>
    exact witness_at_sound ok ran
  | succ bits ih =>
    cases slack with
    | zero => exact witness_at_sound ok ran
    | succ slack =>
      cases kept : witnessMasks test bits (slack+1) n tape with
      | none => simp [witnessMasks, kept] at ran
      | some mid =>
        have cleared : witnessMasks test bits slack (n-2^bits) mid = some tail := by
          simpa only [witnessMasks, kept, Option.bind_some] using ran
        simp only [checkMasks, Bool.and_eq_true]
        exact ⟨ih kept, ih cleared⟩

def testWitness (P : List ℕ) (fuel w n p : ℕ) : Bool :=
  if p=2 then decide (2 * digitSumFuel 2 fuel n < w + digitSumFuel 2 fuel (n-w))
  else
    decide (p∈P) && decide (3 * digitSumFuel p fuel n <
      w + digitSumFuel p fuel (2*n) + digitSumFuel p fuel (n-w))

theorem test_witness_sound (P : List ℕ) (fuel w n p : ℕ)
    (verified : testWitness P fuel w n p = true) :
    decide (fastBlocked P.toFinset fuel w n) = true := by
  apply decide_eq_true
  by_cases two : p=2
  · simp only [testWitness, if_pos two] at verified
    exact Or.inl (of_decide_eq_true verified)
  · simp only [testWitness, if_neg two, Bool.and_eq_true] at verified
    exact Or.inr ⟨p, List.mem_toFinset.mpr (of_decide_eq_true verified.1), of_decide_eq_true verified.2⟩

theorem bound_from_witness_masks {P : List ℕ} {w n s : ℕ} {tape tail : List ℕ}
    (primes : ∀ p∈P, p.Prime ∧ 2≤p)
    (ran : witnessMasks (testWitness P (demand w+s+1) w)
      (demand w+s) s (2^(demand w+s)-1) tape = some tail)
    (h : n.descFactorial w ∣ n.centralBinom) : 2^(demand w+s)≤n :=
  bound_from_mask_slack (fun p hp => primes p (List.mem_toFinset.mp hp))
    (witness_masks_sound (test_witness_sound P _ w) ran) h

end Erdos396FirstShell

#print axioms Erdos396FirstShell.witness_masks_sound
#print axioms Erdos396FirstShell.test_witness_sound
#print axioms Erdos396FirstShell.bound_from_witness_masks
