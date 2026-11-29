import LegendreObstruction
import LucasCheck

/-! The one first-shell candidate not excluded by the small primes. -/
namespace Erdos396FirstShell

private theorem prime_577 : (577 : ℕ).Prime := by
  refine Erdos396Eighteen.check_prime 577 5 10
    [(2, 6), (3, 2)] (by decide) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · decide +kernel
  · decide +kernel

private theorem prime_1031 : (1031 : ℕ).Prime := by
  refine Erdos396Eighteen.check_prime 1031 14 11
    [(2, 1), (5, 1), (103, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime_2309 : (2309 : ℕ).Prime := by
  refine Erdos396Eighteen.check_prime 2309 2 12
    [(2, 2), (577, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · decide +kernel
  · exact prime_577

private theorem prime_13553 : (13553 : ℕ).Prime := by
  refine Erdos396Eighteen.check_prime 13553 3 14
    [(2, 4), (7, 1), (11, 2)] (by decide) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime_27107 : (27107 : ℕ).Prime := by
  refine Erdos396Eighteen.check_prime 27107 2 15
    [(2, 1), (13553, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · decide +kernel
  · exact prime_13553

private theorem prime_88667 : (88667 : ℕ).Prime := by
  refine Erdos396Eighteen.check_prime 88667 2 17
    [(2, 1), (43, 1), (1031, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact prime_1031

private theorem prime_207811 : (207811 : ℕ).Prime := by
  refine Erdos396Eighteen.check_prime 207811 3 18
    [(2, 1), (3, 2), (5, 1), (2309, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact prime_2309

private theorem prime_862831273 : (862831273 : ℕ).Prime := by
  refine Erdos396Eighteen.check_prime 862831273 5 30
    [(2, 3), (3, 1), (173, 1), (207811, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact prime_207811

private theorem prime_8628312731 : (8628312731 : ℕ).Prime := by
  refine Erdos396Eighteen.check_prime 8628312731 2 34
    [(2, 1), (5, 1), (862831273, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact prime_862831273

private theorem prime_248857419834659684869 : (248857419834659684869 : ℕ).Prime := by
  refine Erdos396Eighteen.check_prime 248857419834659684869 2 68
    [(2, 2), (3, 1), (27107, 1), (88667, 1), (8628312731, 1)] (by decide) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact prime_27107
  · exact prime_88667
  · exact prime_8628312731

theorem exceptional_prime : (248857419834659684869 : ℕ).Prime := prime_248857419834659684869

theorem exceptional_shift_dvd : (248857419834659684869 : ℕ) ∣ 316912650057057341578082779135 - 5 := by decide +kernel

theorem exceptional_endpoint_blocked :
    ¬ (316912650057057341578082779135 : ℕ).descFactorial 100 ∣ (316912650057057341578082779135 : ℕ).centralBinom := by
  exact legendre_failure exceptional_prime (by decide) (by decide +kernel)

#print axioms Erdos396FirstShell.exceptional_prime
#print axioms Erdos396FirstShell.exceptional_shift_dvd
#print axioms Erdos396FirstShell.exceptional_endpoint_blocked

end Erdos396FirstShell
