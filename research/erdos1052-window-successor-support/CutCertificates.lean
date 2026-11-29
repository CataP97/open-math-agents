import SmallSuccessors

/-! Verify finite candidate cutoffs using divisors of the prime or its half-successor. -/

namespace Erdos1052WindowSupport

open Finset Erdos1052WindowResidue

def blockedPrimes : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,359}

theorem blocked_arithmetic : ∀ q ∈ blockedPrimes,
    q.Prime ∧ q ≠ 2 ∧ q < 13947 ∧ q ≠ 223 ∧ q ≠ 607 ∧ q ≠ 7933 := by decide +kernel

inductive CutWitness where
  | composite (divisor : ℕ)
  | blocked (divisor : ℕ)

def verifies (p : ℕ) : CutWitness → Prop
  | .composite d => 1 < d ∧ d < p ∧ d ∣ p
  | .blocked q => q ∈ blockedPrimes ∧ q ∣ (p+1)/2

instance decideVerifies (p : ℕ) (w : CutWitness) : Decidable (verifies p w) := by
  cases w <;> unfold verifies <;> infer_instance

def checkCut (k : ℕ) (records : List CutWitness) : Prop :=
  ∀ i : Fin records.length, verifies (2^(k+1)*(i.val+1)+1) (records.get i)

instance decideCheckCut (k : ℕ) (records : List CutWitness) :
    Decidable (checkCut k records) := by
  unfold checkCut
  infer_instance

theorem checked_cut_lower {k p : ℕ} (records : List CutWitness) (checked : checkCut k records)
    (prime : p.Prime) (placed : 2^(k+1) ∣ p-1)
    (excluded : ∀ q ∈ blockedPrimes, ¬ q ∣ (p+1)/2) :
    2^(k+1)*(records.length+1)+1 ≤ p := by
  have pos := prime.pos
  have p2 := prime.two_le
  obtain ⟨x,hx⟩ := placed
  have asFactor : p=2^(k+1)*x+1 := by omega
  have x1 : 1 ≤ x := by
    by_contra! h
    have zero : x=0 := by omega
    rw [zero,mul_zero] at asFactor
    omega
  have limit : records.length+1 ≤ x := by
    by_contra! small
    let i : Fin records.length := ⟨x-1,by omega⟩
    have posI : i.val+1=x := by dsimp [i]; omega
    have bad := checked i
    rw [posI,←asFactor] at bad
    cases hw : records.get i with
    | composite d =>
      rw [hw] at bad
      obtain ⟨d1,dp,dd⟩ := bad
      rcases (Nat.dvd_prime prime).mp dd with h | h <;> omega
    | blocked q =>
      rw [hw] at bad
      exact excluded q bad.1 bad.2
  rw [asFactor]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ limit) _

theorem forbidden_for_window {n D p : ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (known : mandatorySimplePrimes ⊆ n.primeFactors)
    (simple : ∀ q∈mandatorySimplePrimes, n.factorization q=1)
    (repeatedLarge : ∀ q∈n.primeFactors, q≠2 → 2≤n.factorization q → 25000≤q)
    (combined : (usedProduct*D)*halfSuccessorProduct D ∣ n)
    (separate : Nat.Coprime (usedProduct*D) (halfSuccessorProduct D)) (hp : p∈D.primeFactors) :
    ∀ q ∈ blockedPrimes, ¬ q ∣ (p+1)/2 := by
  intro q hq bad
  have hQ : (p+1)/2∣halfSuccessorProduct D :=
    Finset.dvd_prod_of_mem (fun x : ℕ => (x+1)/2) hp
  obtain ⟨prime,odd,small,h223,h607,h7933⟩ := blocked_arithmetic q hq
  rcases small_successor_primes perfect known simple repeatedLarge combined separate
    prime odd small (bad.trans hQ) with eq | eq | eq
  · exact h223 eq
  · exact h607 eq
  · exact h7933 eq

end Erdos1052WindowSupport

#print axioms Erdos1052WindowSupport.blocked_arithmetic
#print axioms Erdos1052WindowSupport.checked_cut_lower
#print axioms Erdos1052WindowSupport.forbidden_for_window
