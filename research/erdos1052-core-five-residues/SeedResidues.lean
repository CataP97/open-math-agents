import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H2_R1
import SourceBudgets

/-! The residues of primes in the seed when five is the sole repeated odd prime. -/

namespace Erdos1052CoreFiveResidues

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3
  (two_mod_four_facts two_pow_mod_three mod_four_of_dvd_two_pow_even_add_one seed_dvd_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H2_R1
  (five_square_in_seed_iff)

theorem seed_dvd_number {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hPos : 0 < padicValNat 2 n) :
    1 + 2^padicValNat 2 n ∣ n := by
  have hEven : Even (2^padicValNat 2 n) :=
    even_iff_two_dvd.mpr (dvd_pow_self _ hPos.ne')
  have hOdd : Odd (1 + 2^padicValNat 2 n) := by simpa only [add_comm] using hEven.add_one
  apply hOdd.coprime_two_right.dvd_of_dvd_mul_left
  simpa only [add_comm] using seed_dvd_two_mul hn hPos

theorem seed_five_not_squared {a : ℕ} (hFive : ¬ 5 ∣ a) : ¬ 5^2 ∣ 1 + 2^a := by
  intro h
  have hRes := (five_square_in_seed_iff a).mp h
  exact hFive (Nat.dvd_of_mod_eq_zero (by omega))

private theorem no_square_outside_five {n p : ℕ}
    (hCore : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q = 5)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) : ¬ p^2 ∣ n :=
  fun h => hp5 ((hCore p).mp ⟨hp, hp2, h⟩)

private theorem single_prime_exponent {n p : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (hDvd : p ∣ n) (hSquare : ¬ p^2 ∣ n) :
    n.factorization p = 1 := by
  have hPos := hp.factorization_pos_of_dvd hn hDvd
  by_contra h
  exact hSquare ((hp.pow_dvd_iff_le_factorization hn).mpr (by omega))

/-- The 3-adic ledger permits at most one simple odd prime of residue
two modulo three outside the repeated prime five. -/
theorem at_most_one_three_supplier {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hCore : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 5)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hp5 : p ≠ 5) (hq5 : q ≠ 5)
    (hp3 : p % 3 = 2) (hq3 : q % 3 = 2) : p = q := by
  by_contra hNe
  have hN := hn.2.ne'
  have hThree : Nat.Prime 3 := by decide
  have hLimit : n.factorization 3 ≤ 1 := by
    by_contra! h
    have hSquare := (hThree.pow_dvd_iff_le_factorization (k := 2) hN).mpr (by omega)
    exact (no_square_outside_five hCore hThree (by decide) (by decide)) hSquare
  have hContrib (r : ℕ) (hr : r ∈ n.primeFactors)
      (hr2 : r ≠ 2) (hr5 : r ≠ 5) (hr3 : r % 3 = 2) :
      1 ≤ (1+r^n.factorization r).factorization 3 := by
    obtain ⟨hPrime, hDiv, _⟩ := Nat.mem_primeFactors.mp hr
    have he := single_prime_exponent hN hPrime hDiv (no_square_outside_five hCore hPrime hr2 hr5)
    rw [he, pow_one]
    exact hThree.factorization_pos_of_dvd (by omega)
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hr3]))
  have hPair : ({p,q} : Finset ℕ) ⊆ n.primeFactors := by
    intro r hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl <;> assumption
  have hBalance := Erdos1052SinkBudgets.successor_valuation_balance hn 3
  have hTwo : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [hTwo, zero_add] at hBalance
  have hTooMany : 2 ≤ n.factorization 3 := calc
    2 ≤ (1+p^n.factorization p).factorization 3 + (1+q^n.factorization q).factorization 3 :=
      Nat.add_le_add (hContrib p hp hp2 hp5 hp3) (hContrib q hq hq2 hq5 hq3)
    _ = ∑ r ∈ ({p,q} : Finset ℕ), (1+r^n.factorization r).factorization 3 := by rw [sum_pair hNe]
    _ ≤ ∑ r ∈ n.primeFactors, (1+r^n.factorization r).factorization 3 :=
      sum_le_sum_of_subset_of_nonneg hPair (fun _ _ _ => Nat.zero_le _)
    _ = _ := hBalance
  omega

/-- The seed is squarefree and every prime in it other than five
has residue one modulo twelve. -/
theorem seed_prime_one_mod_twelve {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hCore : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (hMod : padicValNat 2 n % 4 = 2) (hFive : ¬ 5 ∣ padicValNat 2 n)
    (hr : r.Prime) (hr5 : r ≠ 5) (hrD : r ∣ 1 + 2^padicValNat 2 n) :
    r % 12 = 1 := by
  let a := padicValNat 2 n
  let b := 1+2^a
  obtain ⟨ha, hEven, hFiveSeedRev, hNoThreeRev⟩ := two_mod_four_facts hMod
  have hb : b ≠ 0 := by dsimp [b]; positivity
  have hBd : b ∣ n := seed_dvd_number hn (by omega)
  have hFiveSeed : 5 ∣ b := by simpa only [b, add_comm] using hFiveSeedRev
  have hNoThree : ¬ 3 ∣ b := by simpa only [b, add_comm] using hNoThreeRev
  have h4 (p : ℕ) (hp : p.Prime) (hd : p ∣ b) : p % 4 = 1 :=
    mod_four_of_dvd_two_pow_even_add_one hp ha hEven (by simpa only [b, add_comm] using hd)
  have h2 (p : ℕ) (hp : p.Prime) (hd : p ∣ b) : p ≠ 2 := by
    have := h4 p hp hd
    omega
  have hAll : ∀ p ∈ b.primeFactors, b.factorization p = 1 := by
    intro p hp
    obtain ⟨hPrime, hDiv, _⟩ := Nat.mem_primeFactors.mp hp
    refine single_prime_exponent hb hPrime hDiv ?_
    by_cases hEq : p = 5
    · subst p
      exact seed_five_not_squared hFive
    · exact fun hd => no_square_outside_five hCore hPrime (h2 p hPrime hDiv)
        hEq (hd.trans hBd)
  have hProduct : (∏ p ∈ b.primeFactors, p) = b := calc
    _ = ∏ p ∈ b.primeFactors, p^b.factorization p := by
      apply prod_congr rfl
      intro p hp
      rw [hAll p hp, pow_one]
    _ = _ := prod_primeFactors_pow_self hb
  have hThree (p : ℕ) (hp : p ∣ b) : p % 3 ≠ 0 :=
    fun h => hNoThree ((Nat.dvd_of_mod_eq_zero h).trans hp)
  have hr3 : r % 3 = 1 := by
    by_contra hNot
    have hrMod : r % 3 = 2 := by have := hThree r hrD; omega
    have hFiveMem : 5 ∈ b.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide, hFiveSeed, hb⟩
    have hrMem : r ∈ b.primeFactors.erase 5 :=
      mem_erase.mpr ⟨hr5, Nat.mem_primeFactors.mpr ⟨hr, hrD, hb⟩⟩
    let U := (b.primeFactors.erase 5).erase r
    have hEvery (p : ℕ) (hp : p ∈ U) : p % 3 = 1 := by
      have hNe := (mem_erase.mp hp).1
      obtain ⟨hp5, hpMem⟩ := mem_erase.mp (mem_erase.mp hp).2
      obtain ⟨hPrime, hDiv, _⟩ := Nat.mem_primeFactors.mp hpMem
      by_contra hBad
      have hpMod : p % 3 = 2 := by have := hThree p hDiv; omega
      have hpN := Nat.mem_primeFactors.mpr ⟨hPrime, hDiv.trans hBd, hn.2.ne'⟩
      have hrN := Nat.mem_primeFactors.mpr ⟨hr, hrD.trans hBd, hn.2.ne'⟩
      exact hNe (at_most_one_three_supplier hn hCore hpN hrN
        (h2 p hPrime hDiv) (h2 r hr hrD) hp5 hr5 hpMod hrMod)
    have hProductU : (∏ p ∈ U, (p : ZMod 3)) = 1 := by
      apply prod_eq_one
      intro p hp
      apply (ZMod.natCast_eq_natCast_iff p 1 3).mpr
      exact hEvery p hp
    have hSplit : b = 5*r*(∏ p ∈ U, p) := calc
      _ = ∏ p ∈ b.primeFactors, p := hProduct.symm
      _ = 5*(∏ p ∈ b.primeFactors.erase 5, p) :=
        (mul_prod_erase _ (fun p : ℕ => p) hFiveMem).symm
      _ = _ := by
        rw [← mul_prod_erase _ (fun p : ℕ => p) hrMem, mul_assoc]
    have hBMod : b % 3 = 2 := by
      have haEven : a % 2 = 0 := by omega
      rw [show b = 2^a+1 by dsimp [b]; omega, Nat.add_mod, two_pow_mod_three, haEven]
      decide
    have hBcast : (b : ZMod 3) = 2 := (ZMod.natCast_eq_natCast_iff b 2 3).mpr hBMod
    have hrCast : (r : ZMod 3) = 2 := (ZMod.natCast_eq_natCast_iff r 2 3).mpr hrMod
    have hCast := congrArg (fun v : ℕ => (v : ZMod 3)) hSplit
    push_cast at hCast
    rw [hBcast, hrCast, hProductU] at hCast
    exact (by decide : (2 : ZMod 3) ≠ 5*2*1) hCast
  have hr4 := h4 r hr hrD
  omega

#print axioms seed_prime_one_mod_twelve

end Erdos1052CoreFiveResidues
