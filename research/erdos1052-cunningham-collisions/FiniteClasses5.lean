import ExtraPrimes
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! Each case rules out all odd multiples of its displayed divisor. -/

namespace Erdos1052ExtraExponentClasses

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow)

set_option maxRecDepth 15000 in
theorem excludes_1383 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2766 ≠ 1383 := by
  intro center
  have power : 2^1383+1 ∣ 2^a+1 := by
    change a % (2*1383) = 1383 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, collision, _, _, _, _, _⟩ := facts primes policy balance
  have p266152819 : 266152819 ∈ P := 
    root 266152819 prime_266152819 (by decide) (by decide) ((by decide +kernel : 266152819 ∣ 2^1383+1).trans power)
  have p13307641 : 13307641 ∈ P := 
    child 13307641 prime_13307641 (by decide) (by decide) 266152819 p266152819 (by decide +kernel)
  have p37 : 37 ∈ P := 
    child 37 (by norm_num) (by decide) (by decide) 13307641 p13307641 (by decide +kernel)
  have p19 : 19 ∈ P := 
    child 19 (by norm_num) (by decide) (by decide) 37 p37 (by decide +kernel)
  have conflict := collision 5 (by norm_num) (by decide) (by decide) 19 p19 266152819 p266152819
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 15000 in
theorem excludes_1401 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2802 ≠ 1401 := by
  intro center
  have power : 2^1401+1 ∣ 2^a+1 := by
    change a % (2*1401) = 1401 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, square, _, _⟩ := facts primes policy balance
  have p1818499 : 1818499 ∈ P := 
    root 1818499 prime_1818499 (by decide) (by decide) ((by decide +kernel : 1818499 ∣ 2^1401+1).trans power)
  exact square 5 (by norm_num) (by decide) (by decide) 1818499 p1818499 (by decide +kernel)

set_option maxRecDepth 15000 in
theorem excludes_1409 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2818 ≠ 1409 := by
  intro center
  have power : 2^1409+1 ∣ 2^a+1 := by
    change a % (2*1409) = 1409 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, collision, _, _, _, core, _⟩ := facts primes policy balance
  have p121331538019146127595011121161387 : 121331538019146127595011121161387 ∈ P := 
    root 121331538019146127595011121161387 prime_121331538019146127595011121161387 (by decide) (by decide) ((by decide +kernel : 121331538019146127595011121161387 ∣ 2^1409+1).trans power)
  have p661 : 661 ∈ P := 
    core 661 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have p331 : 331 ∈ P := 
    child 331 (by norm_num) (by decide) (by decide) 661 p661 (by decide +kernel)
  have p83 : 83 ∈ P := 
    child 83 (by norm_num) (by decide) (by decide) 331 p331 (by decide +kernel)
  have conflict := collision 7 (by norm_num) (by decide) (by decide) 121331538019146127595011121161387 p121331538019146127595011121161387 83 p83
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 15000 in
theorem excludes_1423 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2846 ≠ 1423 := by
  intro center
  have power : 2^1423+1 ∣ 2^a+1 := by
    change a % (2*1423) = 1423 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, collision, _, _, _, core, _⟩ := facts primes policy balance
  have p112804057 : 112804057 ∈ P := 
    root 112804057 prime_112804057 (by decide) (by decide) ((by decide +kernel : 112804057 ∣ 2^1423+1).trans power)
  have p499133 : 499133 ∈ P := 
    child 499133 prime_499133 (by decide) (by decide) 112804057 p112804057 (by decide +kernel)
  have p41 : 41 ∈ P := 
    child 41 (by norm_num) (by decide) (by decide) 499133 p499133 (by decide +kernel)
  have p661 : 661 ∈ P := 
    core 661 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have p331 : 331 ∈ P := 
    child 331 (by norm_num) (by decide) (by decide) 661 p661 (by decide +kernel)
  have p83 : 83 ∈ P := 
    child 83 (by norm_num) (by decide) (by decide) 331 p331 (by decide +kernel)
  have conflict := collision 7 (by norm_num) (by decide) (by decide) 41 p41 83 p83
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 15000 in
theorem excludes_1429 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2858 ≠ 1429 := by
  intro center
  have power : 2^1429+1 ∣ 2^a+1 := by
    change a % (2*1429) = 1429 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, square, _, _⟩ := facts primes policy balance
  have p1548733385688649 : 1548733385688649 ∈ P := 
    root 1548733385688649 prime_1548733385688649 (by decide) (by decide) ((by decide +kernel : 1548733385688649 ∣ 2^1429+1).trans power)
  exact square 5 (by norm_num) (by decide) (by decide) 1548733385688649 p1548733385688649 (by decide +kernel)

set_option maxRecDepth 15000 in
theorem excludes_1437 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2874 ≠ 1437 := by
  intro center
  have power : 2^1437+1 ∣ 2^a+1 := by
    change a % (2*1437) = 1437 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, square, _, _⟩ := facts primes policy balance
  have p152181510259 : 152181510259 ∈ P := 
    root 152181510259 prime_152181510259 (by decide) (by decide) ((by decide +kernel : 152181510259 ∣ 2^1437+1).trans power)
  have p293 : 293 ∈ P := 
    child 293 (by norm_num) (by decide) (by decide) 152181510259 p152181510259 (by decide +kernel)
  exact square 7 (by norm_num) (by decide) (by decide) 293 p293 (by decide +kernel)

set_option maxRecDepth 15000 in
theorem excludes_1453 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2906 ≠ 1453 := by
  intro center
  have power : 2^1453+1 ∣ 2^a+1 := by
    change a % (2*1453) = 1453 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, square, _, _⟩ := facts primes policy balance
  have p52447489 : 52447489 ∈ P := 
    root 52447489 prime_52447489 (by decide) (by decide) ((by decide +kernel : 52447489 ∣ 2^1453+1).trans power)
  have p1567 : 1567 ∈ P := 
    child 1567 (by norm_num) (by decide) (by decide) 52447489 p52447489 (by decide +kernel)
  exact square 7 (by norm_num) (by decide) (by decide) 1567 p1567 (by decide +kernel)

set_option maxRecDepth 15000 in
theorem excludes_1471 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2942 ≠ 1471 := by
  intro center
  have power : 2^1471+1 ∣ 2^a+1 := by
    change a % (2*1471) = 1471 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, square, _, _⟩ := facts primes policy balance
  have p87238974742151728369 : 87238974742151728369 ∈ P := 
    root 87238974742151728369 prime_87238974742151728369 (by decide) (by decide) ((by decide +kernel : 87238974742151728369 ∣ 2^1471+1).trans power)
  have p1013 : 1013 ∈ P := 
    child 1013 (by norm_num) (by decide) (by decide) 87238974742151728369 p87238974742151728369 (by decide +kernel)
  exact square 13 (by norm_num) (by decide) (by decide) 1013 p1013 (by decide +kernel)

set_option maxRecDepth 15000 in
theorem excludes_1473 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2946 ≠ 1473 := by
  intro center
  have power : 2^1473+1 ∣ 2^a+1 := by
    change a % (2*1473) = 1473 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, square, _, _⟩ := facts primes policy balance
  have p583676251 : 583676251 ∈ P := 
    root 583676251 prime_583676251 (by decide) (by decide) ((by decide +kernel : 583676251 ∣ 2^1473+1).trans power)
  exact square 127 (by norm_num) (by decide) (by decide) 583676251 p583676251 (by decide +kernel)

set_option maxRecDepth 15000 in
theorem excludes_1489 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2978 ≠ 1489 := by
  intro center
  have power : 2^1489+1 ∣ 2^a+1 := by
    change a % (2*1489) = 1489 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, collision, _, _, _, _, _⟩ := facts primes policy balance
  have p98860422229961209 : 98860422229961209 ∈ P := 
    root 98860422229961209 prime_98860422229961209 (by decide) (by decide) ((by decide +kernel : 98860422229961209 ∣ 2^1489+1).trans power)
  have p12344417513 : 12344417513 ∈ P := 
    root 12344417513 prime_12344417513 (by decide) (by decide) ((by decide +kernel : 12344417513 ∣ 2^1489+1).trans power)
  have conflict := collision 13 (by norm_num) (by decide) (by decide) 98860422229961209 p98860422229961209 12344417513 p12344417513
    (by decide +kernel) (by decide +kernel)
  omega

end Erdos1052ExtraExponentClasses

#print axioms Erdos1052ExtraExponentClasses.excludes_1383
#print axioms Erdos1052ExtraExponentClasses.excludes_1401
#print axioms Erdos1052ExtraExponentClasses.excludes_1409
#print axioms Erdos1052ExtraExponentClasses.excludes_1423
#print axioms Erdos1052ExtraExponentClasses.excludes_1429
#print axioms Erdos1052ExtraExponentClasses.excludes_1437
#print axioms Erdos1052ExtraExponentClasses.excludes_1453
#print axioms Erdos1052ExtraExponentClasses.excludes_1471
#print axioms Erdos1052ExtraExponentClasses.excludes_1473
#print axioms Erdos1052ExtraExponentClasses.excludes_1489
