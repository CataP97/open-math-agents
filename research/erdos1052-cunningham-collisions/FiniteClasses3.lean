import ExtraPrimes
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! Each case rules out all odd multiples of its displayed divisor. -/

namespace Erdos1052ExtraExponentClasses

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow)

set_option maxRecDepth 15000 in
theorem excludes_939 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 1878 ≠ 939 := by
  intro center
  have power : 2^939+1 ∣ 2^a+1 := by
    change a % (2*939) = 939 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, collision, _, _, _, _, _⟩ := facts primes policy balance
  have p35534561977 : 35534561977 ∈ P := 
    root 35534561977 prime_35534561977 (by decide) (by decide) ((by decide +kernel : 35534561977 ∣ 2^939+1).trans power)
  have p224902291 : 224902291 ∈ P := 
    child 224902291 prime_224902291 (by decide) (by decide) 35534561977 p35534561977 (by decide +kernel)
  have p269 : 269 ∈ P := 
    child 269 (by norm_num) (by decide) (by decide) 224902291 p224902291 (by decide +kernel)
  have p79 : 79 ∈ P := 
    child 79 (by norm_num) (by decide) (by decide) 35534561977 p35534561977 (by decide +kernel)
  have conflict := collision 5 (by norm_num) (by decide) (by decide) 269 p269 79 p79
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 15000 in
theorem excludes_953 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 1906 ≠ 953 := by
  intro center
  have power : 2^953+1 ∣ 2^a+1 := by
    change a % (2*953) = 953 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, collision, _, _, _, _, _⟩ := facts primes policy balance
  have p425796183929 : 425796183929 ∈ P := 
    root 425796183929 prime_425796183929 (by decide) (by decide) ((by decide +kernel : 425796183929 ∣ 2^953+1).trans power)
  have p19 : 19 ∈ P := 
    child 19 (by norm_num) (by decide) (by decide) 425796183929 p425796183929 (by decide +kernel)
  have conflict := collision 5 (by norm_num) (by decide) (by decide) 19 p19 425796183929 p425796183929
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 15000 in
theorem excludes_983 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 1966 ≠ 983 := by
  intro center
  have power : 2^983+1 ∣ 2^a+1 := by
    change a % (2*983) = 983 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, square, _, _⟩ := facts primes policy balance
  have p880060241 : 880060241 ∈ P := 
    root 880060241 prime_880060241 (by decide) (by decide) ((by decide +kernel : 880060241 ∣ 2^983+1).trans power)
  have p97 : 97 ∈ P := 
    child 97 (by norm_num) (by decide) (by decide) 880060241 p880060241 (by decide +kernel)
  exact square 7 (by norm_num) (by decide) (by decide) 97 p97 (by decide +kernel)

set_option maxRecDepth 15000 in
theorem excludes_1033 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2066 ≠ 1033 := by
  intro center
  have power : 2^1033+1 ∣ 2^a+1 := by
    change a % (2*1033) = 1033 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, square, _, _⟩ := facts primes policy balance
  have p24651922299337 : 24651922299337 ∈ P := 
    root 24651922299337 prime_24651922299337 (by decide) (by decide) ((by decide +kernel : 24651922299337 ∣ 2^1033+1).trans power)
  have p586153 : 586153 ∈ P := 
    child 586153 prime_586153 (by decide) (by decide) 24651922299337 p24651922299337 (by decide +kernel)
  exact square 89 (by norm_num) (by decide) (by decide) 586153 p586153 (by decide +kernel)

set_option maxRecDepth 15000 in
theorem excludes_1051 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2102 ≠ 1051 := by
  intro center
  have power : 2^1051+1 ∣ 2^a+1 := by
    change a % (2*1051) = 1051 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, square, _, _⟩ := facts primes policy balance
  have p26015176530521 : 26015176530521 ∈ P := 
    root 26015176530521 prime_26015176530521 (by decide) (by decide) ((by decide +kernel : 26015176530521 ∣ 2^1051+1).trans power)
  have p226073453 : 226073453 ∈ P := 
    child 226073453 prime_226073453 (by decide) (by decide) 26015176530521 p26015176530521 (by decide +kernel)
  have p37678909 : 37678909 ∈ P := 
    child 37678909 prime_37678909 (by decide) (by decide) 226073453 p226073453 (by decide +kernel)
  have p3767891 : 3767891 ∈ P := 
    child 3767891 prime_3767891 (by decide) (by decide) 37678909 p37678909 (by decide +kernel)
  have p313991 : 313991 ∈ P := 
    child 313991 prime_313991 (by decide) (by decide) 3767891 p3767891 (by decide +kernel)
  exact square 7 (by norm_num) (by decide) (by decide) 313991 p313991 (by decide +kernel)

set_option maxRecDepth 15000 in
theorem excludes_1059 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2118 ≠ 1059 := by
  intro center
  have power : 2^1059+1 ∣ 2^a+1 := by
    change a % (2*1059) = 1059 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, collision, _, _, _, _, _⟩ := facts primes policy balance
  have p3286329043 : 3286329043 ∈ P := 
    root 3286329043 prime_3286329043 (by decide) (by decide) ((by decide +kernel : 3286329043 ∣ 2^1059+1).trans power)
  have p1797773 : 1797773 ∈ P := 
    child 1797773 prime_1797773 (by decide) (by decide) 3286329043 p3286329043 (by decide +kernel)
  have p117598477011619 : 117598477011619 ∈ P := 
    root 117598477011619 prime_117598477011619 (by decide) (by decide) ((by decide +kernel : 117598477011619 ∣ 2^1059+1).trans power)
  have conflict := collision 11 (by norm_num) (by decide) (by decide) 1797773 p1797773 117598477011619 p117598477011619
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 15000 in
theorem excludes_1063 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2126 ≠ 1063 := by
  intro center
  have power : 2^1063+1 ∣ 2^a+1 := by
    change a % (2*1063) = 1063 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, _, _, separate⟩ := facts primes policy balance
  have p114584129081 : 114584129081 ∈ P := 
    root 114584129081 prime_114584129081 (by decide) (by decide) ((by decide +kernel : 114584129081 ∣ 2^1063+1).trans power)
  have p13071427 : 13071427 ∈ P := 
    child 13071427 prime_13071427 (by decide) (by decide) 114584129081 p114584129081 (by decide +kernel)
  have p1741 : 1741 ∈ P := 
    child 1741 (by norm_num) (by decide) (by decide) 13071427 p13071427 (by decide +kernel)
  exact separate 67 (by norm_num) (by decide) (by decide) (by decide +kernel) 1741 p1741 (by decide +kernel)

set_option maxRecDepth 15000 in
theorem excludes_1069 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2138 ≠ 1069 := by
  intro center
  have power : 2^1069+1 ∣ 2^a+1 := by
    change a % (2*1069) = 1069 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, collision, _, _, _, core, _⟩ := facts primes policy balance
  have p661 : 661 ∈ P := 
    core 661 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have p331 : 331 ∈ P := 
    child 331 (by norm_num) (by decide) (by decide) 661 p661 (by decide +kernel)
  have p83 : 83 ∈ P := 
    child 83 (by norm_num) (by decide) (by decide) 331 p331 (by decide +kernel)
  have p7681945177 : 7681945177 ∈ P := 
    root 7681945177 prime_7681945177 (by decide) (by decide) ((by decide +kernel : 7681945177 ∣ 2^1069+1).trans power)
  have p7573 : 7573 ∈ P := 
    child 7573 (by norm_num) (by decide) (by decide) 7681945177 p7681945177 (by decide +kernel)
  have conflict := collision 7 (by norm_num) (by decide) (by decide) 83 p83 7573 p7573
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 15000 in
theorem excludes_1087 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2174 ≠ 1087 := by
  intro center
  have power : 2^1087+1 ∣ 2^a+1 := by
    change a % (2*1087) = 1087 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, collision, _, _, _, _, _⟩ := facts primes policy balance
  have p121398914459 : 121398914459 ∈ P := 
    root 121398914459 prime_121398914459 (by decide) (by decide) ((by decide +kernel : 121398914459 ∣ 2^1087+1).trans power)
  have p227 : 227 ∈ P := 
    child 227 (by norm_num) (by decide) (by decide) 121398914459 p121398914459 (by decide +kernel)
  have p19 : 19 ∈ P := 
    child 19 (by norm_num) (by decide) (by decide) 227 p227 (by decide +kernel)
  have conflict := collision 5 (by norm_num) (by decide) (by decide) 19 p19 121398914459 p121398914459
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 15000 in
theorem excludes_1109 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2218 ≠ 1109 := by
  intro center
  have power : 2^1109+1 ∣ 2^a+1 := by
    change a % (2*1109) = 1109 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, square, _, _⟩ := facts primes policy balance
  have p314468041 : 314468041 ∈ P := 
    root 314468041 prime_314468041 (by decide) (by decide) ((by decide +kernel : 314468041 ∣ 2^1109+1).trans power)
  have p22462003 : 22462003 ∈ P := 
    child 22462003 prime_22462003 (by decide) (by decide) 314468041 p314468041 (by decide +kernel)
  have p16183 : 16183 ∈ P := 
    child 16183 (by norm_num) (by decide) (by decide) 22462003 p22462003 (by decide +kernel)
  exact square 17 (by norm_num) (by decide) (by decide) 16183 p16183 (by decide +kernel)

set_option maxRecDepth 15000 in
theorem excludes_1129 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2258 ≠ 1129 := by
  intro center
  have power : 2^1129+1 ∣ 2^a+1 := by
    change a % (2*1129) = 1129 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, collision, _, _, _, core, _⟩ := facts primes policy balance
  have p5297035427 : 5297035427 ∈ P := 
    root 5297035427 prime_5297035427 (by decide) (by decide) ((by decide +kernel : 5297035427 ∣ 2^1129+1).trans power)
  have p15451 : 15451 ∈ P := 
    child 15451 (by norm_num) (by decide) (by decide) 5297035427 p5297035427 (by decide +kernel)
  have p3863 : 3863 ∈ P := 
    child 3863 (by norm_num) (by decide) (by decide) 15451 p15451 (by decide +kernel)
  have p661 : 661 ∈ P := 
    core 661 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have p331 : 331 ∈ P := 
    child 331 (by norm_num) (by decide) (by decide) 661 p661 (by decide +kernel)
  have p83 : 83 ∈ P := 
    child 83 (by norm_num) (by decide) (by decide) 331 p331 (by decide +kernel)
  have conflict := collision 7 (by norm_num) (by decide) (by decide) 3863 p3863 83 p83
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 15000 in
theorem excludes_1163 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2326 ≠ 1163 := by
  intro center
  have power : 2^1163+1 ∣ 2^a+1 := by
    change a % (2*1163) = 1163 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, collision, _, _, _, core, _⟩ := facts primes policy balance
  have p59301371 : 59301371 ∈ P := 
    root 59301371 prime_59301371 (by decide) (by decide) ((by decide +kernel : 59301371 ∣ 2^1163+1).trans power)
  have p67 : 67 ∈ P := 
    core 67 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have conflict := collision 17 (by norm_num) (by decide) (by decide) 59301371 p59301371 67 p67
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 15000 in
theorem excludes_1201 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2402 ≠ 1201 := by
  intro center
  have power : 2^1201+1 ∣ 2^a+1 := by
    change a % (2*1201) = 1201 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, _, _, separate⟩ := facts primes policy balance
  have p2983620281 : 2983620281 ∈ P := 
    root 2983620281 prime_2983620281 (by decide) (by decide) ((by decide +kernel : 2983620281 ∣ 2^1201+1).trans power)
  exact separate 67 (by norm_num) (by decide) (by decide) (by decide +kernel) 2983620281 p2983620281 (by decide +kernel)

end Erdos1052ExtraExponentClasses

#print axioms Erdos1052ExtraExponentClasses.excludes_939
#print axioms Erdos1052ExtraExponentClasses.excludes_953
#print axioms Erdos1052ExtraExponentClasses.excludes_983
#print axioms Erdos1052ExtraExponentClasses.excludes_1033
#print axioms Erdos1052ExtraExponentClasses.excludes_1051
#print axioms Erdos1052ExtraExponentClasses.excludes_1059
#print axioms Erdos1052ExtraExponentClasses.excludes_1063
#print axioms Erdos1052ExtraExponentClasses.excludes_1069
#print axioms Erdos1052ExtraExponentClasses.excludes_1087
#print axioms Erdos1052ExtraExponentClasses.excludes_1109
#print axioms Erdos1052ExtraExponentClasses.excludes_1129
#print axioms Erdos1052ExtraExponentClasses.excludes_1163
#print axioms Erdos1052ExtraExponentClasses.excludes_1201
