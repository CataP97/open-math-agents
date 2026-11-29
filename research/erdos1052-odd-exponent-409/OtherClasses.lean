import Exclude409

/-! Two obstructions sharing the forced prime 67. -/

namespace Erdos1052Class409

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow)

theorem collides_with_sixty_seven {a d q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*3^11*(∏ p ∈ P, p))
    (qp : q.Prime) (q2 : q ≠ 2) (q3 : q ≠ 3) (q67 : q ≠ 67)
    (qd : q ∣ 2^d+1) (q17 : 17 ∣ q+1) :
    a % (2*d) ≠ d := by
  intro center
  have seed : 2^d+1 ∣ 2^a+1 := by
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have allowed : ∀ c, c.Prime → c ∣ 3^11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨_, root, uniq, _, _, _, core, _⟩ := facts hP allowed balance
  have qr := root q qp q2 (by simpa using q3) (qd.trans seed)
  have h67 := core 67 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact q67 (uniq 17 (by norm_num) (by decide) (by decide) q qr 67 h67
    q17 (by decide))

theorem avoids_269_and_353 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*3^11*(∏ p ∈ P, p)) :
    a % 538 ≠ 269 ∧ a % 706 ≠ 353 := by
  constructor
  · exact collides_with_sixty_seven (d := 269) hP balance prime_424255915796187428893811
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact collides_with_sixty_seven (d := 353) hP balance prime_3803909572078746837295094051706948091
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end Erdos1052Class409

#print axioms Erdos1052Class409.collides_with_sixty_seven
#print axioms Erdos1052Class409.avoids_269_and_353
