import FermatKernelCapacityBase
import FermatNine

/-! An odd supplier outside the three forced Fermat factors in the F₉ stratum. -/

namespace Erdos1052FermatNine

open Finset Erdos1052FermatKernel Erdos1052FermatPrimes Erdos1052FermatCrossSupply

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem odd_turnover_bound {r e seed stages v : ℕ}
    (hCount : r ≤ 20) (hSlots : stages+3 ≤ r) (hSeed : seed ≤ 1)
    (hBalance : e = seed+stages+v) : e ≤ 18+v := by omega

/-- Once the charge from the 2-component is bounded by the kernel slots,
the three Fermat-nine factors cannot supply all demands among themselves. -/
theorem outside_supply_at_least_twelve_F9 {n : ℕ} {S : Finset ℕ} (h : Branch n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hDen : ∀ z ∈ S, S.card + 3 ≤ z)
    (hAdmissible : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hThick : 2501 / 2500 < ∏ z ∈ S, (1+5/(z : ℚ)))
    (ha : padicValNat 2 n % 1024 = 512) :
    ∃ p ∈ primes, 64 ≤ n.factorization p ∧
      12 ≤ ∑ q ∈ (n.primeFactors.erase 2) \ primes, (1+q^n.factorization q).factorization p := by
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
  have hCount := thick_kernel_card_le_twenty hDen hAdmissible hThick
  apply outside_supply_of_large_demand (B := 18) (M := 12) h.perfect.2 hUodd hCard.le
  · exact fun p hp => ⟨(info hp).1,(info hp).2.1⟩
  · intro p hp
    obtain ⟨hpPrime,hp4,hp3,hBase,hBaseSq,hCop⟩ := info hp
    have hp2 := Nat.ne_of_gt ((by decide : 2 < 4).trans_le hp4)
    have hslots := seed_repetition_consumes_kernel_slots (b := 512) h
      (by decide) (by decide) ha hS hpPrime hp2 hp3 hBase hCop hU
      (fun q hq => (info hq).2.2.2.1)
    have hBal := fermat_seed_supply_balance (b := 512) h.perfect
      (by decide) ha hpPrime hp2 hBase hCop
    have hFermatOne : padicValNat p (2^512+1) ≤ 1 := by
      let : Fact p.Prime := ⟨hpPrime⟩
      have h := (not_congr
        (padicValNat_dvd_iff_le (p := p) (n := 2) (by positivity : (2:ℕ)^512+1 ≠ 0))).mp hBaseSq
      exact Nat.lt_succ_iff.mp (Nat.lt_of_not_ge h)
    simp only [component] at hBal
    exact odd_turnover_bound hCount (by simpa only [hCard] using hslots) hFermatOne hBal
  · exact fun _ hp _ hq hne => cross hp hq hne
  · refine ⟨p49,by decide +kernel,?_⟩
    have hD := (prime_7455602825647884208337395736200454918783366342657.pow_dvd_iff_le_factorization
      h.perfect.2.ne').mp hF.2.1
    exact hD

#print axioms outside_supply_at_least_twelve_F9

end Erdos1052FermatNine
