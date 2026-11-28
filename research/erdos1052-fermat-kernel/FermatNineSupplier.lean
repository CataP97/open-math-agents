import FermatKernelCapacityBase
import FermatNine

/-! An odd supplier outside the three forced Fermat factors in the F₉ stratum. -/

namespace Erdos1052FermatNine

open Finset Erdos1052FermatKernel Erdos1052FermatPrimes Erdos1052FermatCrossSupply

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem odd_turnover_bound {R r e seed stages v : ℕ}
    (hCount : r ≤ R) (hSlots : stages+4 ≤ r) (hSeed : seed ≤ 1)
    (hBalance : e = seed+stages+v) : e ≤ (R-3)+v := by omega

private theorem smallest_fermat_nine_prime {p : ℕ} (hp : p ∈ primes) :
    2424833 ≤ p := by
  simp only [primes,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  all_goals decide +kernel

/-- The small repeated prime leaves one fewer slot for the initial
Fermat factors and the new factors created by the even seed. -/
theorem outside_supply_F9_with_smaller_repeat {n R : ℕ} {S : Finset ℕ} (h : Branch n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hCount : S.card ≤ R) (hSmall : ∃ p ∈ S, p < 2424833)
    (ha : padicValNat 2 n % 1024 = 512) :
    ∃ p ∈ primes, 64 ≤ n.factorization p ∧
      64 ≤ (R-3)+2+(∑ q ∈ (n.primeFactors.erase 2) \ primes,
        (1+q^n.factorization q).factorization p) := by
  let p49 : ℕ := 7455602825647884208337395736200454918783366342657
  have hF := forced_F9 h ha
  have hCard : primes.card = 3 := by decide +kernel
  have hU : primes ⊆ S := by
    intro p hp
    obtain ⟨hpPrime,hp4,_,_,_,_⟩ := info hp
    refine (hS p).mpr ⟨hpPrime, Nat.ne_of_gt ((by decide : 2 < 4).trans_le hp4), ?_⟩
    simp only [primes, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact (Nat.pow_dvd_pow _ (by decide : 2 ≤ 4)).trans hF.1
    · exact (Nat.pow_dvd_pow _ (by decide : 2 ≤ 64)).trans hF.2.1
    · exact (Nat.pow_dvd_pow _ (by decide : 2 ≤ 4)).trans hF.2.2
  have hUodd : primes ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hpPrime,hp2,hd⟩ := (hS p).mp (hU hp)
    exact mem_erase.mpr ⟨hp2,Nat.mem_primeFactors.mpr
      ⟨hpPrime,(dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans hd,h.perfect.2.ne'⟩⟩
  apply outside_supply_of_sixtyfour (B := R-3) h.perfect.2 hUodd hCard.le
  · exact fun p hp => ⟨(info hp).1,
      (by decide : 256 ≤ 2424833).trans (smallest_fermat_nine_prime hp)⟩
  · intro p hp
    obtain ⟨hpPrime,hp4,hp3,hBase,hBaseSq,hCop⟩ := info hp
    have hp2 := Nat.ne_of_gt ((by decide : 2 < 4).trans_le hp4)
    have hslots := seed_slots_with_smaller_member (b := 512) h
      (by decide) (by decide) ha hS hpPrime hp2 hp3 hBase hCop hU
      (fun q hq => (info hq).2.2.2.1)
      (smallest_fermat_nine_prime hp) (fun q hq => smallest_fermat_nine_prime hq) hSmall
    have hBal := fermat_seed_supply_balance (b := 512) h.perfect
      (by decide) ha hpPrime hp2 hBase hCop
    have hFermatOne : padicValNat p (2^512+1) ≤ 1 := by
      let : Fact p.Prime := ⟨hpPrime⟩
      have h := (not_congr
        (padicValNat_dvd_iff_le (p := p) (n := 2) (by positivity : (2:ℕ)^512+1 ≠ 0))).mp hBaseSq
      exact Nat.lt_succ_iff.mp (Nat.lt_of_not_ge h)
    simp only [component] at hBal
    exact odd_turnover_bound hCount (by simpa only [hCard,Nat.add_assoc] using hslots) hFermatOne hBal
  · exact fun _ hp _ hq hne => cross hp hq hne
  · refine ⟨p49,by decide +kernel,?_⟩
    have hD := (prime_7455602825647884208337395736200454918783366342657.pow_dvd_iff_le_factorization
      h.perfect.2.ne').mp hF.2.1
    exact hD

/-- In the 223/991/1783 family, the improved bound is 45 external
copies for one of the three initial factors in the F₉ stratum. -/
theorem outside_supply_at_least_fortyfive_F9 {n : ℕ} {S : Finset ℕ} (h : Branch n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hDen : ∀ z ∈ S, S.card + 3 ≤ z)
    (hAdmissible : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hThick : 2501 / 2500 < ∏ z ∈ S, (1+5/(z : ℚ)))
    (ha : padicValNat 2 n % 1024 = 512) :
    ∃ p ∈ primes, 64 ≤ n.factorization p ∧
      45 ≤ ∑ q ∈ (n.primeFactors.erase 2) \ primes, (1+q^n.factorization q).factorization p := by
  have hCount := thick_kernel_card_le_twenty hDen hAdmissible hThick
  have hSmall := kernel_has_small_member_of_mass (M := 2424833)
    (by decide) hCount (by decide +kernel) hThick
  obtain ⟨p,hp,hE,hSupply⟩ := outside_supply_F9_with_smaller_repeat h hS hCount hSmall ha
  change 64 ≤ 19+(∑ q ∈ (n.primeFactors.erase 2) \ primes,
    (1+q^n.factorization q).factorization p) at hSupply
  exact ⟨p,hp,hE,by omega⟩

theorem outside_supply_at_least_twelve_F9 {n : ℕ} {S : Finset ℕ} (h : Branch n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hDen : ∀ z ∈ S, S.card + 3 ≤ z)
    (hAdmissible : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hThick : 2501 / 2500 < ∏ z ∈ S, (1+5/(z : ℚ)))
    (ha : padicValNat 2 n % 1024 = 512) :
    ∃ p ∈ primes, 64 ≤ n.factorization p ∧
      12 ≤ ∑ q ∈ (n.primeFactors.erase 2) \ primes, (1+q^n.factorization q).factorization p := by
  obtain ⟨p,hp,hE,hSupply⟩ := outside_supply_at_least_fortyfive_F9 h hS hDen hAdmissible hThick ha
  exact ⟨p,hp,hE,(by decide : 12 ≤ 45).trans hSupply⟩

/-- The 223/607 family allows a larger kernel, but still forces at
least 21 external copies for one initial factor in the F₉ stratum. -/
theorem outside_supply_at_least_twentyone_F9_thick_607 {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hLow : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hDen : ∀ z ∈ S, S.card + 3 ≤ z)
    (hAdmissible : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hThick : 5001 / 5000 < ∏ z ∈ S, (1+5/(z : ℚ)))
    (ha : padicValNat 2 n % 1024 = 512) :
    ∃ p ∈ primes, 64 ≤ n.factorization p ∧
      21 ≤ ∑ q ∈ (n.primeFactors.erase 2) \ primes, (1+q^n.factorization q).factorization p := by
  have hBranch := branch_of_thick_607 h hLow h5 h19 h223 hS hDen hAdmissible
  have hCount := thick_607_kernel_card_le_fortyfour hDen hAdmissible hThick
  have hSmall := kernel_has_small_member_of_mass (M := 2424833)
    (by decide) hCount (by decide +kernel) hThick
  obtain ⟨p,hp,hE,hSupply⟩ := outside_supply_F9_with_smaller_repeat hBranch hS hCount hSmall ha
  change 64 ≤ 43+(∑ q ∈ (n.primeFactors.erase 2) \ primes,
    (1+q^n.factorization q).factorization p) at hSupply
  exact ⟨p,hp,hE,by omega⟩

#print axioms outside_supply_at_least_twelve_F9
#print axioms outside_supply_at_least_fortyfive_F9
#print axioms outside_supply_at_least_twentyone_F9_thick_607

end Erdos1052FermatNine
