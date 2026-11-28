import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import FermatPrimes

/-! Restrictions on the repeated odd factors of the 223/991/1783 branch. -/

namespace Erdos1052FermatKernel

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_pow_dvd_of_odd_mul)

def component (n z : ℕ) : ℕ := 1 + z ^ n.factorization z

theorem component_dvd {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) : component n z ∣ 2 * n := by
  rw [← prod_eq_two_mul h]
  exact dvd_prod_of_mem _ hz

private theorem component_pair_dvd {n z s : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hs : s ∈ n.primeFactors) (hne : z ≠ s) :
    component n z * component n s ∣ 2 * n := by
  have hsub : {z,s} ⊆ n.primeFactors := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact hz
    · obtain rfl := mem_singleton.mp hp
      exact hs
  have H := prod_dvd_prod_of_subset {z,s} n.primeFactors (component n) hsub
  rw [prod_insert (show z ∉ ({s} : Finset ℕ) by simpa using hne), prod_singleton] at H
  exact H.trans (dvd_of_eq (prod_eq_two_mul h))

private theorem prime_mem_of_fermat_factor {n z b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hz2 : z ≠ 2)
    (hFactor : z ∣ 2^b + 1) (hStratum : padicValNat 2 n % (2*b) = b) :
    z ∈ n.primeFactors := by
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have hd := component_dvd h h2
  unfold component at hd
  rw [Nat.factorization_def n Nat.prime_two] at hd
  have h1 : z ∣ 1 + 2^b := by simpa [Nat.add_comm] using hFactor
  have hdiv := h1.trans ((one_add_pow_dvd_of_odd_mul (z := 2) hStratum).trans hd)
  exact Nat.mem_primeFactors.mpr
    ⟨hz,(hz.dvd_mul.mp hdiv).resolve_left
      (fun hq => hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp hq)),h.2.ne'⟩

/-- Each repeated prime has a lower bound which grows with the kernel cardinality. -/
theorem admissible_kernel_prime_bound {S : Finset ℕ}
    (hDen : ∀ z ∈ S, S.card + 3 ≤ z)
    (hProd : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    {z : ℕ} (hz : z ∈ S) : 2101*S.card + 6299 ≤ 4*z := by
  let f (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))
  have hpos (p : ℕ) (hp : p ∈ S) : 0 < (p : ℚ) - 2 - (S.card : ℚ) := by
    have hd : (S.card : ℚ) + 3 ≤ (p : ℚ) := by exact_mod_cast hDen p hp
    linarith
  have hunit : ∀ p ∈ S, 1 ≤ f p := by
    intro p hp
    apply (le_div_iff₀ (hpos p hp)).mpr
    have : (0 : ℚ) ≤ (S.card : ℚ) := by positivity
    linarith
  have hSingle : ∏ p ∈ ({z} : Finset ℕ), f p ≤ ∏ p ∈ S, f p :=
    prod_le_prod_of_subset_of_one_le (singleton_subset_iff.mpr hz)
      (fun p hp => zero_le_one.trans (hunit p ((singleton_subset_iff.mpr hz) hp)))
      (fun p hp _ => hunit p hp)
  have hv : f z ≤ 2101/2097 := by simpa using hSingle.trans hProd
  have hzbound := (div_le_iff₀ (hpos z hz)).mp hv
  have hR : (2101 : ℚ)*(S.card : ℚ) + 6299 ≤ 4*(z : ℚ) := by linarith
  exact_mod_cast hR

structure Branch (n : ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  low_primes : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 991 ∨ q = 1783
  five : 5 ∣ n
  nineteen : 19 ∣ n
  two_twenty_three : 223 ∣ n
  low_simple : ∀ q : ℕ, q.Prime → q ≠ 2 → q < 1899 → ¬q^2 ∣ n

/-- The admissibility inequality shows that all the specified small odd primes
are simple in the thick-kernel branch. -/
theorem branch_of_admissible_with_whitelist {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hLow : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 991 ∨ q = 1783)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hDen : ∀ z ∈ S, S.card + 3 ≤ z)
    (hProd : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    Branch n := by
  refine ⟨h,hLow,h5,h19,h223,?_⟩
  intro q hq hq2 hsmall hsq
  have hz := (hS q).mpr ⟨hq,hq2,hsq⟩
  have hCard : 1 ≤ S.card := card_pos.mpr ⟨q,hz⟩
  have hineq := admissible_kernel_prime_bound hDen hProd hz
  omega

theorem branch_of_admissible {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hLow : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hDen : ∀ z ∈ S, S.card + 3 ≤ z)
    (hProd : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    Branch n :=
  branch_of_admissible_with_whitelist h (fun q hq hqn hqL => by
    have := hLow q hq hqn hqL
    tauto) h5 h19 h223 hS hDen hProd

/-- The thick 223/607 family has the same exclusion list for the small
primes used in the Fermat exponent certificates. -/
theorem branch_of_thick_607 {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hLow : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hDen : ∀ z ∈ S, S.card + 3 ≤ z)
    (hProd : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    Branch n :=
  branch_of_admissible_with_whitelist h (fun q hq hqn hqL => by
    have := hLow q hq hqn (hqL.trans (by decide : 1899 < 2100))
    tauto) h5 h19 h223 hS hDen hProd

private theorem simple_component {n s : ℕ} (h : Branch n)
    (hs : s.Prime) (hs2 : s ≠ 2) (hsD : s ∣ n) (hsLow : s < 1899) :
    s ∈ n.primeFactors ∧ component n s = 1+s := by
  have hm := Nat.mem_primeFactors.mpr ⟨hs,hsD,h.perfect.2.ne'⟩
  have hp := hs.factorization_pos_of_dvd h.perfect.2.ne' hsD
  have hsq := h.low_simple s hs hs2 hsLow
  rw [hs.pow_dvd_iff_le_factorization h.perfect.2.ne'] at hsq
  exact ⟨hm,by simp [component,show n.factorization s = 1 by omega]⟩

theorem component_avoids_consumed_prime {n z q s : ℕ} (h : Branch n)
    (hz : z ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2) (hqLow : q < 1899)
    (hs : s.Prime) (hs2 : s ≠ 2) (hsD : s ∣ n) (hsLow : s < 1899)
    (hzs : z ≠ s) (hDiv : q ∣ 1+s) :
    ¬ q ∣ component n z := by
  intro hzDiv
  obtain ⟨hsMem,hsComp⟩ := simple_component h hs hs2 hsD hsLow
  have hd1 : q ∣ component n s := hsComp ▸ hDiv
  have hd2 : q ^ 2 ∣ component n z * component n s := by
    rw [pow_two]
    exact Nat.mul_dvd_mul hzDiv hd1
  have hd3 := hd2.trans (component_pair_dvd h.perfect hz hsMem hzs)
  have hc : (q^2).Coprime 2 := (hq.coprime_iff_not_dvd.mpr
    (fun he => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp he))).pow_left _
  exact h.low_simple q hq hq2 hqLow (hc.dvd_of_dvd_mul_left hd3)

private theorem component_avoids_missing_prime {n z q : ℕ} (h : Branch n)
    (hz : z ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2) (hqLow : q < 1899)
    (hne : q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 19 ∧ q ≠ 31 ∧ q ≠ 223 ∧ q ≠ 607 ∧ q ≠ 991 ∧ q ≠ 1783) :
    ¬ q ∣ component n z := by
  intro hh
  have hd := hq.dvd_mul.mp (hh.trans (component_dvd h.perfect hz))
  have hn := hd.resolve_left (fun he => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp he))
  have hpossible := h.low_primes q hq hn hqLow
  tauto

private theorem component_avoids_small_prime {n z q : ℕ} (h : Branch n)
    (hz : z ∈ n.primeFactors) (hzLarge : 223 < z) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqLow : q < 1899) (hqRemaining : q ≠ 19 ∧ q ≠ 31 ∧ q ≠ 223 ∧ q ≠ 607 ∧ q ≠ 991 ∧ q ≠ 1783) :
    ¬ q ∣ component n z := by
  by_cases h3 : q = 3
  · subst q
    exact component_avoids_consumed_prime h hz (by decide) (by decide) (by decide)
      (s := 5) (by decide) (by decide) h.five (by decide) (by omega) (by decide)
  by_cases h5 : q = 5
  · subst q
    exact component_avoids_consumed_prime h hz (by decide) (by decide) (by decide)
      (s := 19) (by decide) (by decide) h.nineteen (by decide) (by omega) (by decide)
  by_cases h7 : q = 7
  · subst q
    exact component_avoids_consumed_prime h hz (by decide) (by decide) (by decide)
      (s := 223) (by norm_num) (by decide) h.two_twenty_three (by decide) (by omega) (by decide)
  exact component_avoids_missing_prime h hz hq hq2 hqLow
    ⟨h3,h5,h7,hqRemaining⟩

/-- One small-prime obstruction eliminates an entire dyadic stratum of the
exponent of an odd component. -/
theorem force_next_power_two {n z q e₀ : ℕ} (h : Branch n)
    (hz : z ∈ n.primeFactors) (hzLarge : 223 < z) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqLow : q < 1899) (hqRemaining : q ≠ 19 ∧ q ≠ 31 ∧ q ≠ 223 ∧ q ≠ 607 ∧ q ≠ 991 ∧ q ≠ 1783)
    (hBad : q ∣ 1+z^e₀) (hPrev : e₀ ∣ n.factorization z) :
    2*e₀ ∣ n.factorization z := by
  by_cases he0 : e₀ = 0
  · simp [he0] at hPrev ⊢
    exact hPrev
  obtain ⟨m, hm⟩ := hPrev
  by_cases hEven : Even m
  · obtain ⟨k,hk⟩ := hEven
    exact ⟨k,by rw [hm,hk]; ring⟩
  have hOdd : Odd m := Nat.not_even_iff_odd.mp hEven
  have hd := Odd.nat_add_dvd_pow_add_pow (z^e₀) 1 hOdd
  rw [one_pow,← pow_mul, ← hm, Nat.add_comm (z^e₀), Nat.add_comm (z^n.factorization z)] at hd
  exact False.elim (component_avoids_small_prime h hz hzLarge hq hq2 hqLow hqRemaining (hBad.trans hd))


private def smallObstructionPrime (q : ℕ) : Prop :=
  q.Prime ∧ q ≠ 2 ∧ q < 1899 ∧
  (q ≠ 19 ∧ q ≠ 31 ∧ q ≠ 223 ∧ q ≠ 607 ∧ q ≠ 991 ∧ q ≠ 1783)

private instance (q : ℕ) : Decidable (smallObstructionPrime q) := by
  unfold smallObstructionPrime
  infer_instance

private def validObstructions (z : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | e, q :: rest => smallObstructionPrime q ∧ q ∣ 1+z^e ∧
      validObstructions z (2*e) rest

private instance (z e : ℕ) (l : List ℕ) : Decidable (validObstructions z e l) := by
  induction l generalizing e with
  | nil => exact isTrue trivial
  | cons q rest ih =>
    letI := ih (2*e)
    unfold validObstructions
    infer_instance

private theorem obstruction_list_multiple {n z : ℕ} (h : Branch n)
    (hz : z ∈ n.primeFactors) (hzLarge : 223 < z) (l : List ℕ) (e : ℕ)
    (hValid : validObstructions z e l) (hPrev : e ∣ n.factorization z) :
    2^l.length * e ∣ n.factorization z := by
  induction l generalizing e with
  | nil => simpa using hPrev
  | cons q rest ih =>
    obtain ⟨⟨hq,hq2,hqLow,hqRemain⟩,hBad,hOther⟩ := hValid
    have hd := force_next_power_two h hz hzLarge hq hq2 hqLow hqRemain hBad hPrev
    simpa [pow_succ,mul_assoc] using ih (2*e) hOther hd

private theorem power_dvd_of_fermat_obstructions {n z b : ℕ} (h : Branch n)
    (hz : z.Prime) (hzLarge : 223 < z) (hFact : z ∣ 2^b+1)
    (hStratum : padicValNat 2 n % (2*b) = b) (l : List ℕ)
    (hValid : validObstructions z 1 l) :
    z ^ (2^l.length) ∣ n := by
  have hzMem := prime_mem_of_fermat_factor h.perfect hz (by omega) hFact hStratum
  have hD : 2^l.length ∣ n.factorization z := by
    simpa using obstruction_list_multiple h hzMem hzLarge l 1 hValid (one_dvd _)
  have hPos := hz.factorization_pos_of_dvd h.perfect.2.ne' (Nat.dvd_of_mem_primeFactors hzMem)
  exact (hz.pow_dvd_iff_le_factorization h.perfect.2.ne').mpr (Nat.le_of_dvd hPos hD)

open Erdos1052FermatPrimes

/-- Forced prime powers when the two-component exponent has v₂ = 7. -/
theorem forced_F7 {n : ℕ} (h : Branch n)
    (hStratum : padicValNat 2 n % 256 = 128) :
    (59649589127497217 : ℕ) ^ 16 ∣ n ∧
    (5704689200685129054721 : ℕ) ^ 8 ∣ n := by
  refine ⟨?_, ?_⟩
  · exact power_dvd_of_fermat_obstructions h prime_59649589127497217
      (by decide +kernel) (b := 128) (by decide +kernel) hStratum [3, 5, 97, 113] (by decide +kernel)
  · exact power_dvd_of_fermat_obstructions h prime_5704689200685129054721
      (by decide +kernel) (b := 128) (by decide +kernel) hStratum [7, 277, 17] (by decide +kernel)

/-- Forced prime powers when the two-component exponent has v₂ = 8. -/
theorem forced_F8 {n : ℕ} (h : Branch n)
    (hStratum : padicValNat 2 n % 512 = 256) :
    (1238926361552897 : ℕ) ^ 8 ∣ n := by
  exact power_dvd_of_fermat_obstructions h prime_1238926361552897
      (by decide +kernel) (b := 256) (by decide +kernel) hStratum [3, 5, 17] (by decide +kernel)

/-- Forced prime powers when the two-component exponent has v₂ = 9. -/
theorem forced_F9 {n : ℕ} (h : Branch n)
    (hStratum : padicValNat 2 n % 1024 = 512) :
    (2424833 : ℕ) ^ 4 ∣ n ∧
    (7455602825647884208337395736200454918783366342657 : ℕ) ^ 64 ∣ n ∧
    (741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 : ℕ) ^ 4 ∣ n := by
  refine ⟨?_, ?_, ?_⟩
  · exact power_dvd_of_fermat_obstructions h prime_2424833
      (by decide +kernel) (b := 512) (by decide +kernel) hStratum [3, 5] (by decide +kernel)
  · exact power_dvd_of_fermat_obstructions h prime_7455602825647884208337395736200454918783366342657
      (by decide +kernel) (b := 512) (by decide +kernel) hStratum [3, 5, 41, 17, 257, 193] (by decide +kernel)
  · exact power_dvd_of_fermat_obstructions h prime_741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737
      (by decide +kernel) (b := 512) (by decide +kernel) hStratum [3, 5] (by decide +kernel)

/-- Forced prime powers when the two-component exponent has v₂ = 10. -/
theorem forced_F10 {n : ℕ} (h : Branch n)
    (hStratum : padicValNat 2 n % 2048 = 1024) :
    (45592577 : ℕ) ^ 64 ∣ n ∧
    (6487031809 : ℕ) ^ 2 ∣ n := by
  refine ⟨?_, ?_⟩
  · exact power_dvd_of_fermat_obstructions h prime_45592577
      (by decide +kernel) (b := 1024) (by decide +kernel) hStratum [3, 5, 41, 17, 97, 577] (by decide +kernel)
  · exact power_dvd_of_fermat_obstructions h prime_6487031809
      (by decide +kernel) (b := 1024) (by decide +kernel) hStratum [5] (by decide +kernel)

/-- Forced prime powers when the two-component exponent has v₂ = 11. -/
theorem forced_F11 {n : ℕ} (h : Branch n)
    (hStratum : padicValNat 2 n % 4096 = 2048) :
    (319489 : ℕ) ^ 8 ∣ n ∧
    (974849 : ℕ) ^ 8 ∣ n ∧
    (167988556341760475137 : ℕ) ^ 4 ∣ n ∧
    (3560841906445833920513 : ℕ) ^ 4 ∣ n := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact power_dvd_of_fermat_obstructions h prime_319489
      (by decide +kernel) (b := 2048) (by decide +kernel) hStratum [5, 37, 17] (by decide +kernel)
  · exact power_dvd_of_fermat_obstructions h prime_974849
      (by decide +kernel) (b := 2048) (by decide +kernel) hStratum [3, 13, 281] (by decide +kernel)
  · exact power_dvd_of_fermat_obstructions h prime_167988556341760475137
      (by decide +kernel) (b := 2048) (by decide +kernel) hStratum [17, 5] (by decide +kernel)
  · exact power_dvd_of_fermat_obstructions h prime_3560841906445833920513
      (by decide +kernel) (b := 2048) (by decide +kernel) hStratum [3, 5] (by decide +kernel)

/-- Forced prime powers when the two-component exponent has v₂ = 12. -/
theorem forced_F12 {n : ℕ} (h : Branch n)
    (hStratum : padicValNat 2 n % 8192 = 4096) :
    (114689 : ℕ) ^ 2 ∣ n ∧
    (26017793 : ℕ) ^ 4 ∣ n ∧
    (63766529 : ℕ) ^ 4 ∣ n ∧
    (190274191361 : ℕ) ^ 2 ∣ n ∧
    (1256132134125569 : ℕ) ^ 2 ∣ n ∧
    (568630647535356955169033410940867804839360742060818433 : ℕ) ^ 4 ∣ n := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact power_dvd_of_fermat_obstructions h prime_114689
      (by decide +kernel) (b := 4096) (by decide +kernel) hStratum [3] (by decide +kernel)
  · exact power_dvd_of_fermat_obstructions h prime_26017793
      (by decide +kernel) (b := 4096) (by decide +kernel) hStratum [3, 5] (by decide +kernel)
  · exact power_dvd_of_fermat_obstructions h prime_63766529
      (by decide +kernel) (b := 4096) (by decide +kernel) hStratum [3, 13] (by decide +kernel)
  · exact power_dvd_of_fermat_obstructions h prime_190274191361
      (by decide +kernel) (b := 4096) (by decide +kernel) hStratum [3] (by decide +kernel)
  · exact power_dvd_of_fermat_obstructions h prime_1256132134125569
      (by decide +kernel) (b := 4096) (by decide +kernel) hStratum [3] (by decide +kernel)
  · exact power_dvd_of_fermat_obstructions h prime_568630647535356955169033410940867804839360742060818433
      (by decide +kernel) (b := 4096) (by decide +kernel) hStratum [3, 5] (by decide +kernel)

/-- Forced prime powers when the two-component exponent has v₂ = 13. -/
theorem forced_F13 {n : ℕ} (h : Branch n)
    (hStratum : padicValNat 2 n % 16384 = 8192) :
    (2710954639361 : ℕ) ^ 2 ∣ n ∧
    (2663848877152141313 : ℕ) ^ 4 ∣ n ∧
    (3603109844542291969 : ℕ) ^ 4 ∣ n ∧
    (319546020820551643220672513 : ℕ) ^ 4 ∣ n := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact power_dvd_of_fermat_obstructions h prime_2710954639361
      (by decide +kernel) (b := 8192) (by decide +kernel) hStratum [3] (by decide +kernel)
  · exact power_dvd_of_fermat_obstructions h prime_2663848877152141313
      (by decide +kernel) (b := 8192) (by decide +kernel) hStratum [3, 5] (by decide +kernel)
  · exact power_dvd_of_fermat_obstructions h prime_3603109844542291969
      (by decide +kernel) (b := 8192) (by decide +kernel) hStratum [5, 17] (by decide +kernel)
  · exact power_dvd_of_fermat_obstructions h prime_319546020820551643220672513
      (by decide +kernel) (b := 8192) (by decide +kernel) hStratum [3, 5] (by decide +kernel)

#print axioms forced_F7
#print axioms forced_F8
#print axioms forced_F9
#print axioms forced_F10
#print axioms forced_F11
#print axioms forced_F12
#print axioms forced_F13
#print axioms admissible_kernel_prime_bound
#print axioms branch_of_admissible
#print axioms branch_of_thick_607
#print axioms force_next_power_two

end Erdos1052FermatKernel
