import TraceFib
import SeedCarry

/-! The explicit index 317 gives the simultaneous low-digit certificate. -/

namespace Erdos396SevenSeed

private theorem lucas_add_fib (n : ℕ) : lucas n + Nat.fib n = 2 * Nat.fib (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h₀ h₁ =>
    rw [show n+1+1 = n+2 by omega] at h₁
    have h₃ : Nat.fib (n+2+1) = Nat.fib (n+1) + Nat.fib (n+2) := by
      rw [show n+2+1 = (n+1)+2 by omega, Nat.fib_add_two]
    rw [lucas, Nat.fib_add_two (n := n), h₃]
    omega

theorem lucas_fast (n : ℕ) : lucas n = 2 * Nat.fib (n+1) - Nat.fib n := by
  have h := lucas_add_fib n
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem index_317_residues :
    (lucas (2*317)+3) % 16384 = 12382 ∧
    (lucas (2*317)+3) % 94143178827 = 69744270897 ∧
    (lucas (2*317)+3) % 625 = 546 ∧
    (lucas (2*317)+3) % 117649 = 106141 := by
  rw [lucas_fast]
  decide

theorem index_317_supplies_seed :
    ∀ p ∈ ({2,3,5,7} : Finset ℕ),
      ((lucas (2*317)+3).descFactorial 7).factorization p ≤
        (lucas (2*317)+3).centralBinom.factorization p := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  obtain ⟨h2, h3, h5, h7⟩ := index_317_residues
  rcases hp with rfl | rfl | rfl | rfl
  · exact seed_2 h2
  · exact seed_3 h3
  · exact seed_5 h5
  · exact seed_7 h7

#print axioms lucas_fast
#print axioms index_317_residues
#print axioms index_317_supplies_seed

end Erdos396SevenSeed
