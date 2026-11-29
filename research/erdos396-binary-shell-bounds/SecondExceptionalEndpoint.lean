import LegendreObstruction
import LucasCheck

/-! The small endpoint left by the second-shell sieve. -/
namespace Erdos396FirstShell

private theorem second_prime_991 : (991 : ℕ).Prime := by
  refine Erdos396Eighteen.check_prime 991 6 10
    [(2, 1), (3, 2), (5, 1), (11, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem second_prime_47569 : (47569 : ℕ).Prime := by
  refine Erdos396Eighteen.check_prime 47569 17 16
    [(2, 4), (3, 1), (991, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact second_prime_991

private theorem second_prime_1046519 : (1046519 : ℕ).Prime := by
  refine Erdos396Eighteen.check_prime 1046519 11 20
    [(2, 1), (11, 1), (47569, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact second_prime_47569

theorem second_exception_prime : (1046519 : ℕ).Prime := second_prime_1046519

theorem second_exception_blocked {w : ℕ} (h : w = 20 ∨ w = 21) :
    ¬ (1046519 : ℕ).descFactorial w ∣ (1046519 : ℕ).centralBinom := by
  rcases h with rfl | rfl <;>
    exact legendre_failure second_exception_prime (by decide) (by decide +kernel)

#print axioms Erdos396FirstShell.second_exception_prime
#print axioms Erdos396FirstShell.second_exception_blocked

end Erdos396FirstShell
