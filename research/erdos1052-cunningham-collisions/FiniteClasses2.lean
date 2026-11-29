import ExtraPrimes
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! Each case rules out all odd multiples of its displayed divisor. -/

namespace Erdos1052ExtraExponentClasses

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow)

set_option maxRecDepth 15000 in
theorem excludes_601 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 1202 ≠ 601 := by
  intro center
  have power : 2^601+1 ∣ 2^a+1 := by
    change a % (2*601) = 601 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, _, _, separate⟩ := facts primes policy balance
  have p9293424294571360217 : 9293424294571360217 ∈ P := 
    root 9293424294571360217 prime_9293424294571360217 (by decide) (by decide) ((by decide +kernel : 9293424294571360217 ∣ 2^601+1).trans power)
  exact separate 67 (by norm_num) (by decide) (by decide) (by decide +kernel) 9293424294571360217 p9293424294571360217 (by decide +kernel)

set_option maxRecDepth 15000 in
theorem excludes_643 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 1286 ≠ 643 := by
  intro center
  have power : 2^643+1 ∣ 2^a+1 := by
    change a % (2*643) = 643 at center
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
  have p1081756861144651 : 1081756861144651 ∈ P := 
    root 1081756861144651 prime_1081756861144651 (by decide) (by decide) ((by decide +kernel : 1081756861144651 ∣ 2^643+1).trans power)
  have conflict := collision 7 (by norm_num) (by decide) (by decide) 83 p83 1081756861144651 p1081756861144651
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 15000 in
theorem excludes_653 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 1306 ≠ 653 := by
  intro center
  have power : 2^653+1 ∣ 2^a+1 := by
    change a % (2*653) = 653 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, collision, _, _, _, _, _⟩ := facts primes policy balance
  have p1307 : 1307 ∈ P := 
    root 1307 (by norm_num) (by decide) (by decide) ((by decide +kernel : 1307 ∣ 2^653+1).trans power)
  have p109 : 109 ∈ P := 
    child 109 (by norm_num) (by decide) (by decide) 1307 p1307 (by decide +kernel)
  have p12550478467 : 12550478467 ∈ P := 
    root 12550478467 prime_12550478467 (by decide) (by decide) ((by decide +kernel : 12550478467 ∣ 2^653+1).trans power)
  have conflict := collision 11 (by norm_num) (by decide) (by decide) 109 p109 12550478467 p12550478467
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 15000 in
theorem excludes_673 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 1346 ≠ 673 := by
  intro center
  have power : 2^673+1 ∣ 2^a+1 := by
    change a % (2*673) = 673 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, collision, _, _, _, _, _⟩ := facts primes policy balance
  have p1330725593 : 1330725593 ∈ P := 
    root 1330725593 prime_1330725593 (by decide) (by decide) ((by decide +kernel : 1330725593 ∣ 2^673+1).trans power)
  have p283979 : 283979 ∈ P := 
    child 283979 prime_283979 (by decide) (by decide) 1330725593 p1330725593 (by decide +kernel)
  have p4733 : 4733 ∈ P := 
    child 4733 (by norm_num) (by decide) (by decide) 283979 p283979 (by decide +kernel)
  have p263 : 263 ∈ P := 
    child 263 (by norm_num) (by decide) (by decide) 4733 p4733 (by decide +kernel)
  have conflict := collision 11 (by norm_num) (by decide) (by decide) 263 p263 1330725593 p1330725593
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 15000 in
theorem excludes_691 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 1382 ≠ 691 := by
  intro center
  have power : 2^691+1 ∣ 2^a+1 := by
    change a % (2*691) = 691 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, square, _, _⟩ := facts primes policy balance
  have p4668478921 : 4668478921 ∈ P := 
    root 4668478921 prime_4668478921 (by decide) (by decide) ((by decide +kernel : 4668478921 ∣ 2^691+1).trans power)
  exact square 37 (by norm_num) (by decide) (by decide) 4668478921 p4668478921 (by decide +kernel)

set_option maxRecDepth 15000 in
theorem excludes_709 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 1418 ≠ 709 := by
  intro center
  have power : 2^709+1 ∣ 2^a+1 := by
    change a % (2*709) = 709 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, collision, _, _, _, _, _⟩ := facts primes policy balance
  have p5045586197318561 : 5045586197318561 ∈ P := 
    root 5045586197318561 prime_5045586197318561 (by decide) (by decide) ((by decide +kernel : 5045586197318561 ∣ 2^709+1).trans power)
  have p1637 : 1637 ∈ P := 
    child 1637 (by norm_num) (by decide) (by decide) 5045586197318561 p5045586197318561 (by decide +kernel)
  have conflict := collision 7 (by norm_num) (by decide) (by decide) 1637 p1637 5045586197318561 p5045586197318561
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 15000 in
theorem excludes_719 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 1438 ≠ 719 := by
  intro center
  have power : 2^719+1 ∣ 2^a+1 := by
    change a % (2*719) = 719 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, collision, _, _, _, _, _⟩ := facts primes policy balance
  have p34513 : 34513 ∈ P := 
    root 34513 (by norm_num) (by decide) (by decide) ((by decide +kernel : 34513 ∣ 2^719+1).trans power)
  have p17257 : 17257 ∈ P := 
    child 17257 (by norm_num) (by decide) (by decide) 34513 p34513 (by decide +kernel)
  have p8629 : 8629 ∈ P := 
    child 8629 (by norm_num) (by decide) (by decide) 17257 p17257 (by decide +kernel)
  have p3138112889 : 3138112889 ∈ P := 
    root 3138112889 prime_3138112889 (by decide) (by decide) ((by decide +kernel : 3138112889 ∣ 2^719+1).trans power)
  have conflict := collision 5 (by norm_num) (by decide) (by decide) 8629 p8629 3138112889 p3138112889
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 15000 in
theorem excludes_757 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 1514 ≠ 757 := by
  intro center
  have power : 2^757+1 ∣ 2^a+1 := by
    change a % (2*757) = 757 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, square, _, _⟩ := facts primes policy balance
  have p417817067 : 417817067 ∈ P := 
    root 417817067 prime_417817067 (by decide) (by decide) ((by decide +kernel : 417817067 ∣ 2^757+1).trans power)
  exact square 19 (by norm_num) (by decide) (by decide) 417817067 p417817067 (by decide +kernel)

set_option maxRecDepth 15000 in
theorem excludes_761 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 1522 ≠ 761 := by
  intro center
  have power : 2^761+1 ∣ 2^a+1 := by
    change a % (2*761) = 761 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, square, _, _⟩ := facts primes policy balance
  have p1485778288798957523 : 1485778288798957523 ∈ P := 
    root 1485778288798957523 prime_1485778288798957523 (by decide) (by decide) ((by decide +kernel : 1485778288798957523 ∣ 2^761+1).trans power)
  exact square 7 (by norm_num) (by decide) (by decide) 1485778288798957523 p1485778288798957523 (by decide +kernel)

set_option maxRecDepth 15000 in
theorem excludes_811 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 1622 ≠ 811 := by
  intro center
  have power : 2^811+1 ∣ 2^a+1 := by
    change a % (2*811) = 811 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, _, _, _, square, _, _⟩ := facts primes policy balance
  have p7102927740195899 : 7102927740195899 ∈ P := 
    root 7102927740195899 prime_7102927740195899 (by decide) (by decide) ((by decide +kernel : 7102927740195899 ∣ 2^811+1).trans power)
  exact square 5 (by norm_num) (by decide) (by decide) 7102927740195899 p7102927740195899 (by decide +kernel)

set_option maxRecDepth 15000 in
theorem excludes_829 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 1658 ≠ 829 := by
  intro center
  have power : 2^829+1 ∣ 2^a+1 := by
    change a % (2*829) = 829 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, collision, _, _, _, core, _⟩ := facts primes policy balance
  have p661 : 661 ∈ P := 
    core 661 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have p331 : 331 ∈ P := 
    child 331 (by norm_num) (by decide) (by decide) 661 p661 (by decide +kernel)
  have p131147801 : 131147801 ∈ P := 
    root 131147801 prime_131147801 (by decide) (by decide) ((by decide +kernel : 131147801 ∣ 2^829+1).trans power)
  have conflict := collision 83 (by norm_num) (by decide) (by decide) 331 p331 131147801 p131147801
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 15000 in
theorem excludes_857 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 1714 ≠ 857 := by
  intro center
  have power : 2^857+1 ∣ 2^a+1 := by
    change a % (2*857) = 857 at center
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
  have p252182368360125289180898199073630970779 : 252182368360125289180898199073630970779 ∈ P := 
    root 252182368360125289180898199073630970779 prime_252182368360125289180898199073630970779 (by decide) (by decide) ((by decide +kernel : 252182368360125289180898199073630970779 ∣ 2^857+1).trans power)
  have conflict := collision 7 (by norm_num) (by decide) (by decide) 83 p83 252182368360125289180898199073630970779 p252182368360125289180898199073630970779
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 15000 in
theorem excludes_863 {a : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    : a % 1726 ≠ 863 := by
  intro center
  have power : 2^863+1 ∣ 2^a+1 := by
    change a % (2*863) = 863 at center
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, collision, _, _, _, _, _⟩ := facts primes policy balance
  have p535070645969 : 535070645969 ∈ P := 
    root 535070645969 prime_535070645969 (by decide) (by decide) ((by decide +kernel : 535070645969 ∣ 2^863+1).trans power)
  have p29 : 29 ∈ P := 
    child 29 (by norm_num) (by decide) (by decide) 535070645969 p535070645969 (by decide +kernel)
  have conflict := collision 5 (by norm_num) (by decide) (by decide) 29 p29 535070645969 p535070645969
    (by decide +kernel) (by decide +kernel)
  omega

end Erdos1052ExtraExponentClasses

#print axioms Erdos1052ExtraExponentClasses.excludes_601
#print axioms Erdos1052ExtraExponentClasses.excludes_643
#print axioms Erdos1052ExtraExponentClasses.excludes_653
#print axioms Erdos1052ExtraExponentClasses.excludes_673
#print axioms Erdos1052ExtraExponentClasses.excludes_691
#print axioms Erdos1052ExtraExponentClasses.excludes_709
#print axioms Erdos1052ExtraExponentClasses.excludes_719
#print axioms Erdos1052ExtraExponentClasses.excludes_757
#print axioms Erdos1052ExtraExponentClasses.excludes_761
#print axioms Erdos1052ExtraExponentClasses.excludes_811
#print axioms Erdos1052ExtraExponentClasses.excludes_829
#print axioms Erdos1052ExtraExponentClasses.excludes_857
#print axioms Erdos1052ExtraExponentClasses.excludes_863
