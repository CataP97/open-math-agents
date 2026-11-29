import ExtraPrimes
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! Each case rules out all odd multiples of its displayed divisor. -/

namespace Erdos1052ExtraExponentClasses

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow)

set_option maxRecDepth 15000 in
theorem excludes_1217 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2434 ≠ 1217 := by
  intro center
  have power : 2^1217+1 ∣ 2^a+1 := by
    change a % (2*1217) = 1217 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, collision, _, _, _, core, _⟩ := facts primes policy balance
  have p41556581584859030984269154611961743619460332939 : 41556581584859030984269154611961743619460332939 ∈ P := 
    root 41556581584859030984269154611961743619460332939 prime_41556581584859030984269154611961743619460332939 (by decide) (by decide) ((by decide +kernel : 41556581584859030984269154611961743619460332939 ∣ 2^1217+1).trans power)
  have p13 : 13 ∈ P := 
    child 13 (by norm_num) (by decide) (by decide) 41556581584859030984269154611961743619460332939 p41556581584859030984269154611961743619460332939 (by decide +kernel)
  have p661 : 661 ∈ P := 
    core 661 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have p331 : 331 ∈ P := 
    child 331 (by norm_num) (by decide) (by decide) 661 p661 (by decide +kernel)
  have p83 : 83 ∈ P := 
    child 83 (by norm_num) (by decide) (by decide) 331 p331 (by decide +kernel)
  have conflict := collision 7 (by norm_num) (by decide) (by decide) 13 p13 83 p83
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 15000 in
theorem excludes_1231 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2462 ≠ 1231 := by
  intro center
  have power : 2^1231+1 ∣ 2^a+1 := by
    change a % (2*1231) = 1231 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, square, _, _⟩ := facts primes policy balance
  have p5680156935617 : 5680156935617 ∈ P := 
    root 5680156935617 prime_5680156935617 (by decide) (by decide) ((by decide +kernel : 5680156935617 ∣ 2^1231+1).trans power)
  have p20360299 : 20360299 ∈ P := 
    child 20360299 prime_20360299 (by decide) (by decide) 5680156935617 p5680156935617 (by decide +kernel)
  exact square 5 (by norm_num) (by decide) (by decide) 20360299 p20360299 (by decide +kernel)

set_option maxRecDepth 15000 in
theorem excludes_1257 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2514 ≠ 1257 := by
  intro center
  have power : 2^1257+1 ∣ 2^a+1 := by
    change a % (2*1257) = 1257 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, collision, _, _, _, _, _⟩ := facts primes policy balance
  have p5501285641 : 5501285641 ∈ P := 
    root 5501285641 prime_5501285641 (by decide) (by decide) ((by decide +kernel : 5501285641 ∣ 2^1257+1).trans power)
  have p2750642821 : 2750642821 ∈ P := 
    child 2750642821 prime_2750642821 (by decide) (by decide) 5501285641 p5501285641 (by decide +kernel)
  have p21943 : 21943 ∈ P := 
    child 21943 (by norm_num) (by decide) (by decide) 2750642821 p2750642821 (by decide +kernel)
  have p233 : 233 ∈ P := 
    child 233 (by norm_num) (by decide) (by decide) 2750642821 p2750642821 (by decide +kernel)
  have conflict := collision 13 (by norm_num) (by decide) (by decide) 21943 p21943 233 p233
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 15000 in
theorem excludes_1263 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2526 ≠ 1263 := by
  intro center
  have power : 2^1263+1 ∣ 2^a+1 := by
    change a % (2*1263) = 1263 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, square, _, _⟩ := facts primes policy balance
  have p334639213291 : 334639213291 ∈ P := 
    root 334639213291 prime_334639213291 (by decide) (by decide) ((by decide +kernel : 334639213291 ∣ 2^1263+1).trans power)
  have p27449 : 27449 ∈ P := 
    child 27449 (by norm_num) (by decide) (by decide) 334639213291 p334639213291 (by decide +kernel)
  exact square 5 (by norm_num) (by decide) (by decide) 27449 p27449 (by decide +kernel)

set_option maxRecDepth 15000 in
theorem excludes_1291 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2582 ≠ 1291 := by
  intro center
  have power : 2^1291+1 ∣ 2^a+1 := by
    change a % (2*1291) = 1291 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, collision, _, _, _, _, _⟩ := facts primes policy balance
  have p40397701481598169 : 40397701481598169 ∈ P := 
    root 40397701481598169 prime_40397701481598169 (by decide) (by decide) ((by decide +kernel : 40397701481598169 ∣ 2^1291+1).trans power)
  have p16981242584548819 : 16981242584548819 ∈ P := 
    root 16981242584548819 prime_16981242584548819 (by decide) (by decide) ((by decide +kernel : 16981242584548819 ∣ 2^1291+1).trans power)
  have conflict := collision 5 (by norm_num) (by decide) (by decide) 40397701481598169 p40397701481598169 16981242584548819 p16981242584548819
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 15000 in
theorem excludes_1297 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2594 ≠ 1297 := by
  intro center
  have power : 2^1297+1 ∣ 2^a+1 := by
    change a % (2*1297) = 1297 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, collision, _, _, _, _, _⟩ := facts primes policy balance
  have p155752053019 : 155752053019 ∈ P := 
    root 155752053019 prime_155752053019 (by decide) (by decide) ((by decide +kernel : 155752053019 ∣ 2^1297+1).trans power)
  have p3947087 : 3947087 ∈ P := 
    child 3947087 prime_3947087 (by decide) (by decide) 155752053019 p155752053019 (by decide +kernel)
  have p82231 : 82231 ∈ P := 
    child 82231 (by norm_num) (by decide) (by decide) 3947087 p3947087 (by decide +kernel)
  have p19 : 19 ∈ P := 
    child 19 (by norm_num) (by decide) (by decide) 82231 p82231 (by decide +kernel)
  have conflict := collision 5 (by norm_num) (by decide) (by decide) 19 p19 155752053019 p155752053019
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 15000 in
theorem excludes_1299 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2598 ≠ 1299 := by
  intro center
  have power : 2^1299+1 ∣ 2^a+1 := by
    change a % (2*1299) = 1299 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, square, _, _⟩ := facts primes policy balance
  have p37523786929 : 37523786929 ∈ P := 
    root 37523786929 prime_37523786929 (by decide) (by decide) ((by decide +kernel : 37523786929 ∣ 2^1299+1).trans power)
  exact square 7 (by norm_num) (by decide) (by decide) 37523786929 p37523786929 (by decide +kernel)

set_option maxRecDepth 15000 in
theorem excludes_1301 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2602 ≠ 1301 := by
  intro center
  have power : 2^1301+1 ∣ 2^a+1 := by
    change a % (2*1301) = 1301 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, collision, _, _, _, core, _⟩ := facts primes policy balance
  have p15826129842694553 : 15826129842694553 ∈ P := 
    root 15826129842694553 prime_15826129842694553 (by decide) (by decide) ((by decide +kernel : 15826129842694553 ∣ 2^1301+1).trans power)
  have p271 : 271 ∈ P := 
    child 271 (by norm_num) (by decide) (by decide) 15826129842694553 p15826129842694553 (by decide +kernel)
  have p67 : 67 ∈ P := 
    core 67 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have conflict := collision 17 (by norm_num) (by decide) (by decide) 271 p271 67 p67
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 15000 in
theorem excludes_1303 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2606 ≠ 1303 := by
  intro center
  have power : 2^1303+1 ∣ 2^a+1 := by
    change a % (2*1303) = 1303 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, collision, _, _, _, _, _⟩ := facts primes policy balance
  have p53204563686868873577 : 53204563686868873577 ∈ P := 
    root 53204563686868873577 prime_53204563686868873577 (by decide) (by decide) ((by decide +kernel : 53204563686868873577 ∣ 2^1303+1).trans power)
  have p3793 : 3793 ∈ P := 
    child 3793 (by norm_num) (by decide) (by decide) 53204563686868873577 p53204563686868873577 (by decide +kernel)
  have p13 : 13 ∈ P := 
    child 13 (by norm_num) (by decide) (by decide) 53204563686868873577 p53204563686868873577 (by decide +kernel)
  have conflict := collision 7 (by norm_num) (by decide) (by decide) 3793 p3793 13 p13
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 15000 in
theorem excludes_1317 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2634 ≠ 1317 := by
  intro center
  have power : 2^1317+1 ∣ 2^a+1 := by
    change a % (2*1317) = 1317 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, collision, _, _, _, _, _⟩ := facts primes policy balance
  have p13171 : 13171 ∈ P := 
    root 13171 (by norm_num) (by decide) (by decide) ((by decide +kernel : 13171 ∣ 2^1317+1).trans power)
  have p37 : 37 ∈ P := 
    child 37 (by norm_num) (by decide) (by decide) 13171 p13171 (by decide +kernel)
  have p19 : 19 ∈ P := 
    child 19 (by norm_num) (by decide) (by decide) 37 p37 (by decide +kernel)
  have p89 : 89 ∈ P := 
    child 89 (by norm_num) (by decide) (by decide) 13171 p13171 (by decide +kernel)
  have conflict := collision 5 (by norm_num) (by decide) (by decide) 19 p19 89 p89
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 15000 in
theorem excludes_1321 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2642 ≠ 1321 := by
  intro center
  have power : 2^1321+1 ∣ 2^a+1 := by
    change a % (2*1321) = 1321 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, square, _, _⟩ := facts primes policy balance
  have p102725010187 : 102725010187 ∈ P := 
    root 102725010187 prime_102725010187 (by decide) (by decide) ((by decide +kernel : 102725010187 ∣ 2^1321+1).trans power)
  have p41507 : 41507 ∈ P := 
    child 41507 (by norm_num) (by decide) (by decide) 102725010187 p102725010187 (by decide +kernel)
  have p1153 : 1153 ∈ P := 
    child 1153 (by norm_num) (by decide) (by decide) 41507 p41507 (by decide +kernel)
  have p577 : 577 ∈ P := 
    child 577 (by norm_num) (by decide) (by decide) 1153 p1153 (by decide +kernel)
  exact square 17 (by norm_num) (by decide) (by decide) 577 p577 (by decide +kernel)

set_option maxRecDepth 15000 in
theorem excludes_1371 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2742 ≠ 1371 := by
  intro center
  have power : 2^1371+1 ∣ 2^a+1 := by
    change a % (2*1371) = 1371 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, square, _, _⟩ := facts primes policy balance
  have p65721651425737 : 65721651425737 ∈ P := 
    root 65721651425737 prime_65721651425737 (by decide) (by decide) ((by decide +kernel : 65721651425737 ∣ 2^1371+1).trans power)
  exact square 7 (by norm_num) (by decide) (by decide) 65721651425737 p65721651425737 (by decide +kernel)

set_option maxRecDepth 15000 in
theorem excludes_1373 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 2746 ≠ 1373 := by
  intro center
  have power : 2^1373+1 ∣ 2^a+1 := by
    change a % (2*1373) = 1373 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, square, _, _⟩ := facts primes policy balance
  have p810098767097 : 810098767097 ∈ P := 
    root 810098767097 prime_810098767097 (by decide) (by decide) ((by decide +kernel : 810098767097 ∣ 2^1373+1).trans power)
  have p1956760307 : 1956760307 ∈ P := 
    child 1956760307 prime_1956760307 (by decide) (by decide) 810098767097 p810098767097 (by decide +kernel)
  have p18118151 : 18118151 ∈ P := 
    child 18118151 prime_18118151 (by decide) (by decide) 1956760307 p1956760307 (by decide +kernel)
  exact square 13 (by norm_num) (by decide) (by decide) 18118151 p18118151 (by decide +kernel)

end Erdos1052ExtraExponentClasses

#print axioms Erdos1052ExtraExponentClasses.excludes_1217
#print axioms Erdos1052ExtraExponentClasses.excludes_1231
#print axioms Erdos1052ExtraExponentClasses.excludes_1257
#print axioms Erdos1052ExtraExponentClasses.excludes_1263
#print axioms Erdos1052ExtraExponentClasses.excludes_1291
#print axioms Erdos1052ExtraExponentClasses.excludes_1297
#print axioms Erdos1052ExtraExponentClasses.excludes_1299
#print axioms Erdos1052ExtraExponentClasses.excludes_1301
#print axioms Erdos1052ExtraExponentClasses.excludes_1303
#print axioms Erdos1052ExtraExponentClasses.excludes_1317
#print axioms Erdos1052ExtraExponentClasses.excludes_1321
#print axioms Erdos1052ExtraExponentClasses.excludes_1371
#print axioms Erdos1052ExtraExponentClasses.excludes_1373
