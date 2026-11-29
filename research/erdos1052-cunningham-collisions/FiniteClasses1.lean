import ExtraPrimes
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! Each case rules out all odd multiples of its displayed divisor. -/

namespace Erdos1052ExtraExponentClasses

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow)

set_option maxRecDepth 15000 in
theorem excludes_271 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 542 ≠ 271 := by
  intro center
  have power : 2^271+1 ∣ 2^a+1 := by
    change a % (2*271) = 271 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, square, _, _⟩ := facts primes policy balance
  have p1453023029482044854944519555964740294049 : 1453023029482044854944519555964740294049 ∈ P := 
    root 1453023029482044854944519555964740294049 prime_1453023029482044854944519555964740294049 (by decide) (by decide) ((by decide +kernel : 1453023029482044854944519555964740294049 ∣ 2^271+1).trans power)
  exact square 5 (by norm_num) (by decide) (by decide) 1453023029482044854944519555964740294049 p1453023029482044854944519555964740294049 (by decide +kernel)

set_option maxRecDepth 15000 in
theorem excludes_311 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 622 ≠ 311 := by
  intro center
  have power : 2^311+1 ∣ 2^a+1 := by
    change a % (2*311) = 311 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, square, _, _⟩ := facts primes policy balance
  have p21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 : 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 ∈ P := 
    root 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 prime_21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 (by decide) (by decide) ((by decide +kernel : 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 ∣ 2^311+1).trans power)
  exact square 5 (by norm_num) (by decide) (by decide) 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 p21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 (by decide +kernel)

set_option maxRecDepth 15000 in
theorem excludes_313 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 626 ≠ 313 := by
  intro center
  have power : 2^313+1 ∣ 2^a+1 := by
    change a % (2*313) = 313 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, square, _, _⟩ := facts primes policy balance
  have p5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 : 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 ∈ P := 
    root 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 prime_5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 (by decide) (by decide) ((by decide +kernel : 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 ∣ 2^313+1).trans power)
  have p21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 : 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 ∈ P := 
    child 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 prime_21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 (by decide) (by decide) 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 p5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 (by decide +kernel)
  exact square 5 (by norm_num) (by decide) (by decide) 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 p21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 (by decide +kernel)

set_option maxRecDepth 15000 in
theorem excludes_347 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 694 ≠ 347 := by
  intro center
  have power : 2^347+1 ∣ 2^a+1 := by
    change a % (2*347) = 347 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, collision, _, _, _, core, _⟩ := facts primes policy balance
  have p95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 : 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 ∈ P := 
    root 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 prime_95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 (by decide) (by decide) ((by decide +kernel : 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 ∣ 2^347+1).trans power)
  have p661 : 661 ∈ P := 
    core 661 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have conflict := collision 331 (by norm_num) (by decide) (by decide) 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 p95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 661 p661
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 15000 in
theorem excludes_383 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 766 ≠ 383 := by
  intro center
  have power : 2^383+1 ∣ 2^a+1 := by
    change a % (2*383) = 383 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, collision, _, _, _, _, _⟩ := facts primes policy balance
  have p5609122817914313723820539 : 5609122817914313723820539 ∈ P := 
    root 5609122817914313723820539 prime_5609122817914313723820539 (by decide) (by decide) ((by decide +kernel : 5609122817914313723820539 ∣ 2^383+1).trans power)
  have p93485380298571895397009 : 93485380298571895397009 ∈ P := 
    child 93485380298571895397009 prime_93485380298571895397009 (by decide) (by decide) 5609122817914313723820539 p5609122817914313723820539 (by decide +kernel)
  have conflict := collision 5 (by norm_num) (by decide) (by decide) 5609122817914313723820539 p5609122817914313723820539 93485380298571895397009 p93485380298571895397009
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 15000 in
theorem excludes_431 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 862 ≠ 431 := by
  intro center
  have power : 2^431+1 ∣ 2^a+1 := by
    change a % (2*431) = 431 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, collision, _, _, _, _, _⟩ := facts primes policy balance
  have p1807447391779 : 1807447391779 ∈ P := 
    root 1807447391779 prime_1807447391779 (by decide) (by decide) ((by decide +kernel : 1807447391779 ∣ 2^431+1).trans power)
  have p7618003 : 7618003 ∈ P := 
    child 7618003 prime_7618003 (by decide) (by decide) 1807447391779 p1807447391779 (by decide +kernel)
  have p37 : 37 ∈ P := 
    child 37 (by norm_num) (by decide) (by decide) 7618003 p7618003 (by decide +kernel)
  have p19 : 19 ∈ P := 
    child 19 (by norm_num) (by decide) (by decide) 37 p37 (by decide +kernel)
  have conflict := collision 5 (by norm_num) (by decide) (by decide) 19 p19 1807447391779 p1807447391779
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 15000 in
theorem excludes_443 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 886 ≠ 443 := by
  intro center
  have power : 2^443+1 ∣ 2^a+1 := by
    change a % (2*443) = 443 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, collision, _, _, _, core, _⟩ := facts primes policy balance
  have p489333371 : 489333371 ∈ P := 
    root 489333371 prime_489333371 (by decide) (by decide) ((by decide +kernel : 489333371 ∣ 2^443+1).trans power)
  have p67 : 67 ∈ P := 
    core 67 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have conflict := collision 17 (by norm_num) (by decide) (by decide) 489333371 p489333371 67 p67
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 15000 in
theorem excludes_457 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 914 ≠ 457 := by
  intro center
  have power : 2^457+1 ∣ 2^a+1 := by
    change a % (2*457) = 457 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, square, _, _⟩ := facts primes policy balance
  have p6885357560205319573060633896800918448254904729193 : 6885357560205319573060633896800918448254904729193 ∈ P := 
    root 6885357560205319573060633896800918448254904729193 prime_6885357560205319573060633896800918448254904729193 (by decide) (by decide) ((by decide +kernel : 6885357560205319573060633896800918448254904729193 ∣ 2^457+1).trans power)
  have p1451 : 1451 ∈ P := 
    child 1451 (by norm_num) (by decide) (by decide) 6885357560205319573060633896800918448254904729193 p6885357560205319573060633896800918448254904729193 (by decide +kernel)
  exact square 11 (by norm_num) (by decide) (by decide) 1451 p1451 (by decide +kernel)

set_option maxRecDepth 15000 in
theorem excludes_521 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 1042 ≠ 521 := by
  intro center
  have power : 2^521+1 ∣ 2^a+1 := by
    change a % (2*521) = 521 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, square, _, _⟩ := facts primes policy balance
  have p443418473521 : 443418473521 ∈ P := 
    root 443418473521 prime_443418473521 (by decide) (by decide) ((by decide +kernel : 443418473521 ∣ 2^521+1).trans power)
  have p300012499 : 300012499 ∈ P := 
    child 300012499 prime_300012499 (by decide) (by decide) 443418473521 p443418473521 (by decide +kernel)
  exact square 5 (by norm_num) (by decide) (by decide) 300012499 p300012499 (by decide +kernel)

set_option maxRecDepth 15000 in
theorem excludes_547 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 1094 ≠ 547 := by
  intro center
  have power : 2^547+1 ∣ 2^a+1 := by
    change a % (2*547) = 547 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, square, _, _⟩ := facts primes policy balance
  have p1533926272849 : 1533926272849 ∈ P := 
    root 1533926272849 prime_1533926272849 (by decide) (by decide) ((by decide +kernel : 1533926272849 ∣ 2^547+1).trans power)
  exact square 5 (by norm_num) (by decide) (by decide) 1533926272849 p1533926272849 (by decide +kernel)

set_option maxRecDepth 15000 in
theorem excludes_571 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 1142 ≠ 571 := by
  intro center
  have power : 2^571+1 ∣ 2^a+1 := by
    change a % (2*571) = 571 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, _, _, separate⟩ := facts primes policy balance
  have p73205584889 : 73205584889 ∈ P := 
    root 73205584889 prime_73205584889 (by decide) (by decide) ((by decide +kernel : 73205584889 ∣ 2^571+1).trans power)
  exact separate 67 (by norm_num) (by decide) (by decide) (by decide +kernel) 73205584889 p73205584889 (by decide +kernel)

set_option maxRecDepth 15000 in
theorem excludes_593 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 1186 ≠ 593 := by
  intro center
  have power : 2^593+1 ∣ 2^a+1 := by
    change a % (2*593) = 593 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, collision, _, _, _, _, _⟩ := facts primes policy balance
  have p6975729612775483517844546731 : 6975729612775483517844546731 ∈ P := 
    root 6975729612775483517844546731 prime_6975729612775483517844546731 (by decide) (by decide) ((by decide +kernel : 6975729612775483517844546731 ∣ 2^593+1).trans power)
  have p23143 : 23143 ∈ P := 
    child 23143 (by norm_num) (by decide) (by decide) 6975729612775483517844546731 p6975729612775483517844546731 (by decide +kernel)
  have p1187 : 1187 ∈ P := 
    root 1187 (by norm_num) (by decide) (by decide) ((by decide +kernel : 1187 ∣ 2^593+1).trans power)
  have conflict := collision 11 (by norm_num) (by decide) (by decide) 23143 p23143 1187 p1187
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 15000 in
theorem excludes_599 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 1198 ≠ 599 := by
  intro center
  have power : 2^599+1 ∣ 2^a+1 := by
    change a % (2*599) = 599 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, square, _, _⟩ := facts primes policy balance
  have p366994123 : 366994123 ∈ P := 
    root 366994123 prime_366994123 (by decide) (by decide) ((by decide +kernel : 366994123 ∣ 2^599+1).trans power)
  exact square 7 (by norm_num) (by decide) (by decide) 366994123 p366994123 (by decide +kernel)

end Erdos1052ExtraExponentClasses

#print axioms Erdos1052ExtraExponentClasses.excludes_271
#print axioms Erdos1052ExtraExponentClasses.excludes_311
#print axioms Erdos1052ExtraExponentClasses.excludes_313
#print axioms Erdos1052ExtraExponentClasses.excludes_347
#print axioms Erdos1052ExtraExponentClasses.excludes_383
#print axioms Erdos1052ExtraExponentClasses.excludes_431
#print axioms Erdos1052ExtraExponentClasses.excludes_443
#print axioms Erdos1052ExtraExponentClasses.excludes_457
#print axioms Erdos1052ExtraExponentClasses.excludes_521
#print axioms Erdos1052ExtraExponentClasses.excludes_547
#print axioms Erdos1052ExtraExponentClasses.excludes_571
#print axioms Erdos1052ExtraExponentClasses.excludes_593
#print axioms Erdos1052ExtraExponentClasses.excludes_599
