import FermatKernelCapacityBase
import FermatNineOrder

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

private theorem fermat_nine_membership {n : ℕ} {S : Finset ℕ} (h : Branch n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (ha : padicValNat 2 n % 1024 = 512) :
    primes ⊆ S ∧ primes ⊆ n.primeFactors.erase 2 := by
  have hF := forced_F9 h ha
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
  exact ⟨hU,hUodd⟩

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
  obtain ⟨hU,hUodd⟩ := fermat_nine_membership h hS ha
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


/-- All copies supplied to the three F₉ factors by odd components
whose base is outside the three. -/
def totalOutsideSupplyF9 (n : ℕ) : ℕ :=
  ∑ p ∈ primes, ∑ q ∈ (n.primeFactors.erase 2) \ primes, (component n q).factorization p

private theorem sum_fermat_nine_demand {n : ℕ} (h : Branch n)
    (ha : padicValNat 2 n % 1024 = 512) :
    (∀ p ∈ primes, 4 ≤ n.factorization p) ∧
      72 ≤ ∑ p ∈ primes, n.factorization p := by
  obtain ⟨hd₀,hd₁,hd₂⟩ := forced_F9 h ha
  have h₀ := (prime_2424833.pow_dvd_iff_le_factorization h.perfect.2.ne').mp hd₀
  have h₁ := (prime_7455602825647884208337395736200454918783366342657.pow_dvd_iff_le_factorization
      h.perfect.2.ne').mp hd₁
  have h₂ := (prime_741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737.pow_dvd_iff_le_factorization
      h.perfect.2.ne').mp hd₂
  constructor
  · intro p hp
    simp only [primes,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact h₀
    · exact (by decide : 4 ≤ 64).trans h₁
    · exact h₂
  · have h01 : (2424833 : ℕ) ∉ ({7455602825647884208337395736200454918783366342657, 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737} : Finset ℕ) := by decide +kernel
    have h12 : (7455602825647884208337395736200454918783366342657 : ℕ) ∉ ({741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737} : Finset ℕ) := by decide +kernel
    unfold primes
    rw [sum_insert h01,sum_insert h12,sum_singleton]
    exact Nat.add_le_add h₀ (Nat.add_le_add h₁ h₂)

private theorem self_supply_zero {n p : ℕ} (hp : p.Prime) (h : 0 < n.factorization p) :
    (component n p).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  exact fun hD => hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self _ h.ne')).mpr hD)

private theorem scaled_cross_supply_bound {n : ℕ} (hn : 0 < n)
    (hU : primes ⊆ n.primeFactors.erase 2) :
    256 * (∑ p ∈ primes, ∑ q ∈ primes, (component n q).factorization p) ≤
      1536 + 2 * (∑ q ∈ primes, n.factorization q) := by
  let e (q : ℕ) := n.factorization q
  let g (p q : ℕ) := (component n q).factorization p
  have hCard : primes.card = 3 := by decide +kernel
  have hPos (q) (hq : q ∈ primes) : 0 < e q :=
    (info hq).1.factorization_pos_of_dvd hn.ne'
      (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (hU hq)))
  have hEach (q) (hq : q ∈ primes) : 256 * (∑ p ∈ primes, g p q) ≤ 2*(256+e q) := by
    have hSelf : g q q = 0 := self_supply_zero (info hq).1 (hPos q hq)
    have heq : (∑ p ∈ primes.erase q, g p q) = ∑ p ∈ primes, g p q := by
      have ha := add_sum_erase primes (fun p => g p q) hq
      rwa [hSelf,zero_add] at ha
    have hCount : (primes.erase q).card = 2 := by rw [card_erase_of_mem hq,hCard]
    rw [← heq,mul_sum]
    calc
      _ ≤ ∑ _p ∈ primes.erase q, (256+e q) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpq,hpU⟩ := mem_erase.mp hp
        have hpP := (info hpU).1
        have hqP := (info hq).1
        have hp2 := Nat.ne_of_gt ((by decide : 2 < 4).trans_le (info hpU).2.1)
        have hd : ¬ p ∣ q := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hpP hqP).mp h)
        have hV := component_valuation_le hpP hp2 hqP.one_lt hd (hPos q hq)
        have hCross := cross hpU hq hpq.symm
        have hPV := mul_padicValNat_le hpP
          ((by decide : 256 ≤ 2424833).trans (smallest_fermat_nine_prime hpU)) (hPos q hq)
        change g p q ≤ (q^(p-1)-1).factorization p + padicValNat p (e q) at hV
        calc
          256*g p q ≤ 256*(1+padicValNat p (e q)) :=
            Nat.mul_le_mul_left _ (hV.trans (Nat.add_le_add_right hCross _))
          _ = 256 + 256*padicValNat p (e q) := by ring
          _ ≤ 256+e q := Nat.add_le_add_left hPV _
      _ = _ := by simp [hCount]
  change 256*(∑ p ∈ primes, ∑ q ∈ primes, g p q) ≤ 1536+2*(∑ q ∈ primes, e q)
  rw [sum_comm,mul_sum]
  calc
    _ ≤ ∑ q ∈ primes, 2*(256+e q) := sum_le_sum hEach
    _ = _ := by
      simp_rw [Nat.mul_add]
      rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,hCard]
      norm_num
      rw [mul_sum]

/-- The three F₉ seeds share the repeated-prime budget. A high exponent
has a stronger consequence than the unconditional total-supply bound. -/
theorem joint_F9_outside_supply {n : ℕ} {S : Finset ℕ} (h : Branch n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hSmall : ∃ z ∈ S, z < 2424833)
    (ha : padicValNat 2 n % 1024 = 512) :
    73 ≤ totalOutsideSupplyF9 n + S.card ∧
      ((∃ q ∈ primes, 512 ≤ n.factorization q) →
        511 ≤ totalOutsideSupplyF9 n + S.card) := by
  obtain ⟨hU,hUodd⟩ := fermat_nine_membership h hS ha
  obtain ⟨hEach,hDemand⟩ := sum_fermat_nine_demand h ha
  let v (p : ℕ) := padicValNat p (padicValNat 2 n)
  let g (p q : ℕ) := (component n q).factorization p
  let E := ∑ q ∈ primes, n.factorization q
  let I := ∑ p ∈ primes, ∑ q ∈ primes, g p q
  let X := totalOutsideSupplyF9 n
  have hCard : primes.card = 3 := by decide +kernel
  have hSlots := seed_slots_sum_with_smaller_member (b := 512) h (by decide)
    (by decide) ha hS hU (fun p hp => by
      obtain ⟨hpP,hp4,hp3,hpB,_,hpC⟩ := info hp
      exact ⟨hpP,Nat.ne_of_gt ((by decide : 2 < 4).trans_le hp4),hp3,hpB,hpC⟩)
    (fun p hp => smallest_fermat_nine_prime hp) hSmall
  change (∑ p ∈ primes, v p) + primes.card + 1 ≤ S.card at hSlots
  have hBalance : E = primes.card + (∑ p ∈ primes, v p) + I + X := by
    have hEq (p) (hp : p ∈ primes) : n.factorization p =
        1 + v p + (∑ q ∈ primes, g p q) + ∑ q ∈ (n.primeFactors.erase 2) \ primes, g p q := by
      obtain ⟨hpP,hp4,_,hpB,hpSq,hpC⟩ := info hp
      have hb := fermat_seed_supply_balance (b := 512) h.perfect (by decide) ha hpP
        (Nat.ne_of_gt ((by decide : 2 < 4).trans_le hp4)) hpB hpC
      rw [initial_seed_valuation_one hpP hpB hpSq] at hb
      change n.factorization p = 1 + v p + ∑ q ∈ n.primeFactors.erase 2, g p q at hb
      rw [← sum_sdiff (f := g p) hUodd] at hb
      omega
    unfold E I X totalOutsideSupplyF9
    rw [sum_congr rfl hEq]
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
    rfl
  have hHigh (hSome : ∃ q ∈ primes, 512 ≤ n.factorization q) : 511 ≤ X + S.card := by
    obtain ⟨q,hq,hL⟩ := hSome
    have hOther : 8 ≤ ∑ r ∈ primes.erase q, n.factorization r := by
      calc
        8 = ∑ _r ∈ primes.erase q, 4 := by simp [card_erase_of_mem hq,hCard]
        _ ≤ _ := sum_le_sum (fun r hr => hEach r (mem_of_mem_erase hr))
    have hEq : n.factorization q + ∑ r ∈ primes.erase q, n.factorization r = E :=
      add_sum_erase primes _ hq
    have hE : 520 ≤ E := by omega
    have hI : 256*I ≤ 1536+2*E := scaled_cross_supply_bound h.perfect.2 hUodd
    omega
  refine ⟨?_,hHigh⟩
  by_cases hSome : ∃ q ∈ primes, 512 ≤ n.factorization q
  · exact (by decide : 73 ≤ 511).trans (hHigh hSome)
  have hZero : I = 0 := by
    unfold I
    apply sum_eq_zero
    intro p hp
    apply sum_eq_zero
    intro q hq
    by_cases hEq : q = p
    · subst q
      exact self_supply_zero (info hp).1 ((by decide : 0 < 4).trans_le (hEach p hp))
    · apply Nat.factorization_eq_zero_of_not_dvd
      intro hD
      have hd' : p ∣ q^n.factorization q+1 := by
        rw [Nat.add_comm]
        exact hD
      have hSq := cross_supply_requires_512 hp hq hEq hd'
      exact hSome ⟨q,hq,Nat.le_of_dvd ((by decide : 0 < 4).trans_le (hEach q hq)) hSq⟩
  change 72 ≤ E at hDemand
  change 73 ≤ X + S.card
  omega

/-- Total outside supply in the thick 223/991/1783 branch. -/
theorem joint_F9_thick_kernel {n : ℕ} {S : Finset ℕ} (h : Branch n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hDen : ∀ z ∈ S, S.card + 3 ≤ z)
    (hAdmissible : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hThick : 2501 / 2500 < ∏ z ∈ S, (1+5/(z : ℚ)))
    (ha : padicValNat 2 n % 1024 = 512) :
    53 ≤ totalOutsideSupplyF9 n ∧
      ((∃ q ∈ primes, 512 ≤ n.factorization q) → 491 ≤ totalOutsideSupplyF9 n) := by
  have hCount := thick_kernel_card_le_twenty hDen hAdmissible hThick
  have hSmall := kernel_has_small_member_of_mass (M := 2424833)
    (by decide) hCount (by decide +kernel) hThick
  obtain ⟨hLow,hHigh⟩ := joint_F9_outside_supply h hS hSmall ha
  refine ⟨by omega,fun hE => ?_⟩
  have hh := hHigh hE
  omega

/-- Total outside supply in the thick 223/607 branch. -/
theorem joint_F9_thick_607 {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hLow : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hDen : ∀ z ∈ S, S.card + 3 ≤ z)
    (hAdmissible : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hThick : 5001 / 5000 < ∏ z ∈ S, (1+5/(z : ℚ)))
    (ha : padicValNat 2 n % 1024 = 512) :
    29 ≤ totalOutsideSupplyF9 n ∧
      ((∃ q ∈ primes, 512 ≤ n.factorization q) → 467 ≤ totalOutsideSupplyF9 n) := by
  have hBranch := branch_of_thick_607 h hLow h5 h19 h223 hS hDen hAdmissible
  have hCount := thick_607_kernel_card_le_fortyfour hDen hAdmissible hThick
  have hSmall := kernel_has_small_member_of_mass (M := 2424833)
    (by decide) hCount (by decide +kernel) hThick
  obtain ⟨hL,hH⟩ := joint_F9_outside_supply hBranch hS hSmall ha
  refine ⟨by omega,fun hE => ?_⟩
  have hh := hH hE
  omega

#print axioms joint_F9_outside_supply
#print axioms joint_F9_thick_kernel
#print axioms joint_F9_thick_607

end Erdos1052FermatNine
