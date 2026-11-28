import FermatKernelCapacityBase

/-! Instantiations of the Fermat seed capacity bounds. -/

namespace Erdos1052FermatKernel

open Finset Erdos1052FermatPrimes

set_option maxRecDepth 4096
set_option maxHeartbeats 500000

private theorem threshold_sub_one {v e k r : ℕ} (h : e+k ≤ r+1+v) :
    e+k-1 ≤ r+v := by omega

private theorem odd_supply_of_rank_bound {v r c L : ℕ} (hRank : r ≤ c)
    (hSupply : c+L ≤ r+v) : L ≤ v := by omega

/-- Odd components supply at least 46 copies in the F9 stratum.
The cardinality-sensitive inequality also applies at smaller kernel ranks. -/
theorem forced_F9_odd_supply_at_rank {n : ℕ} {S : Finset ℕ} (h : Branch n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (ha : padicValNat 2 n % 1024 = 512) :
    66 ≤ S.card + ∑ q ∈ n.primeFactors.erase 2,
      (1+q^n.factorization q).factorization 7455602825647884208337395736200454918783366342657 := by
  let U : Finset ℕ := {2424833, 7455602825647884208337395736200454918783366342657, 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737}
  have hF := forced_F9 h ha
  have hU : U ⊆ S := by
    intro q hq
    simp only [U, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact kernel_mem_of_forced_power hS prime_2424833
        (by decide +kernel) (by decide +kernel) hF.1
    · exact kernel_mem_of_forced_power hS prime_7455602825647884208337395736200454918783366342657
        (by decide +kernel) (by decide +kernel) hF.2.1
    · exact kernel_mem_of_forced_power hS prime_741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737
        (by decide +kernel) (by decide +kernel) hF.2.2
  have hBaseU : ∀ q ∈ U, q ∣ 2^512+1 := by
    intro q hq
    simp only [U,mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    all_goals decide +kernel
  have hCard : U.card = 3 := by
    change ({2424833, 7455602825647884208337395736200454918783366342657, 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737} : Finset ℕ).card = 3
    decide +kernel
  have hh := odd_supply_from_kernel_capacity (b := 512) (e := 64) h
    (by decide +kernel) (by decide +kernel) ha hS prime_7455602825647884208337395736200454918783366342657
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hU hBaseU hF.2.1
  rw [hCard] at hh
  exact threshold_sub_one hh

theorem forced_F9_odd_supply {n : ℕ} {S : Finset ℕ} (h : Branch n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hDen : ∀ z ∈ S, S.card + 3 ≤ z)
    (hAdmissible : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hThick : 2501 / 2500 < ∏ z ∈ S, (1+5/(z : ℚ)))
    (ha : padicValNat 2 n % 1024 = 512) :
    46 ≤ ∑ q ∈ n.primeFactors.erase 2,
      (1+q^n.factorization q).factorization 7455602825647884208337395736200454918783366342657 := by
  have hc := thick_kernel_card_le_twenty hDen hAdmissible hThick
  exact odd_supply_of_rank_bound hc (forced_F9_odd_supply_at_rank h hS ha)

/-- Odd components supply at least 45 copies in the F10 stratum.
The cardinality-sensitive inequality also applies at smaller kernel ranks. -/
theorem forced_F10_odd_supply_at_rank {n : ℕ} {S : Finset ℕ} (h : Branch n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (ha : padicValNat 2 n % 2048 = 1024) :
    65 ≤ S.card + ∑ q ∈ n.primeFactors.erase 2,
      (1+q^n.factorization q).factorization 45592577 := by
  let U : Finset ℕ := {45592577, 6487031809}
  have hF := forced_F10 h ha
  have hU : U ⊆ S := by
    intro q hq
    simp only [U, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact kernel_mem_of_forced_power hS prime_45592577
        (by decide +kernel) (by decide +kernel) hF.1
    · exact kernel_mem_of_forced_power hS prime_6487031809
        (by decide +kernel) (by decide +kernel) hF.2
  have hBaseU : ∀ q ∈ U, q ∣ 2^1024+1 := by
    intro q hq
    simp only [U,mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl
    all_goals decide +kernel
  have hCard : U.card = 2 := by
    change ({45592577, 6487031809} : Finset ℕ).card = 2
    decide +kernel
  have hh := odd_supply_from_kernel_capacity (b := 1024) (e := 64) h
    (by decide +kernel) (by decide +kernel) ha hS prime_45592577
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hU hBaseU hF.1
  rw [hCard] at hh
  exact threshold_sub_one hh

theorem forced_F10_odd_supply {n : ℕ} {S : Finset ℕ} (h : Branch n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hDen : ∀ z ∈ S, S.card + 3 ≤ z)
    (hAdmissible : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hThick : 2501 / 2500 < ∏ z ∈ S, (1+5/(z : ℚ)))
    (ha : padicValNat 2 n % 2048 = 1024) :
    45 ≤ ∑ q ∈ n.primeFactors.erase 2,
      (1+q^n.factorization q).factorization 45592577 := by
  have hc := thick_kernel_card_le_twenty hDen hAdmissible hThick
  exact odd_supply_of_rank_bound hc (forced_F10_odd_supply_at_rank h hS ha)


/-- If the forced seeds contribute less than the full thickness threshold,
another repeated prime is necessary. -/
private theorem more_kernel_primes {U S : Finset ℕ} (hU : U ⊆ S)
    (hSmall : ∏ z ∈ U, (1+5/(z : ℚ)) ≤ 2501/2500)
    (hThick : 2501/2500 < ∏ z ∈ S, (1+5/(z : ℚ))) :
    U.card < S.card := by
  by_contra! hCard
  have hEq := eq_of_subset_of_card_le hU hCard
  exact (not_lt_of_ge (hEq ▸ hSmall)) hThick

private theorem more_kernel_primes_of_lower {U S : Finset ℕ} {m : ℕ}
    (hU : U ⊆ S) (hm : 0 < m) (hMin : ∀ z ∈ U, m ≤ z)
    (hMass : (1+5/(m : ℚ))^U.card ≤ 2501/2500)
    (hThick : 2501/2500 < ∏ z ∈ S, (1+5/(z : ℚ))) :
    U.card < S.card := by
  apply more_kernel_primes hU _ hThick
  calc
    (∏ z ∈ U, (1+5/(z : ℚ))) ≤ ∏ z ∈ U, (1+5/(m : ℚ)) := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro z hz
      have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
      have hzm : (m : ℚ) ≤ (z : ℚ) := by exact_mod_cast hMin z hz
      apply add_le_add_right
      exact div_le_div_of_nonneg_left (by norm_num) hmQ hzm
    _ = (1+5/(m : ℚ))^U.card := prod_const _
    _ ≤ _ := hMass

/-- The forced F9 seeds alone do not meet the thickness threshold. -/
theorem forced_F9_requires_additional_kernel_prime {n : ℕ} {S : Finset ℕ} (h : Branch n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hThick : 2501/2500 < ∏ z ∈ S, (1+5/(z : ℚ)))
    (ha : padicValNat 2 n % 1024 = 512) : 4 ≤ S.card := by
  let U : Finset ℕ := {2424833, 7455602825647884208337395736200454918783366342657, 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737}
  have hF := forced_F9 h ha
  have hU : U ⊆ S := by
    intro q hq
    simp only [U,mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact kernel_mem_of_forced_power hS prime_2424833
        (by decide +kernel) (by decide +kernel) hF.1
    · exact kernel_mem_of_forced_power hS prime_7455602825647884208337395736200454918783366342657
        (by decide +kernel) (by decide +kernel) hF.2.1
    · exact kernel_mem_of_forced_power hS prime_741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737
        (by decide +kernel) (by decide +kernel) hF.2.2
  have hCard : U.card = 3 := by
    change ({2424833, 7455602825647884208337395736200454918783366342657, 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737} : Finset ℕ).card = 3
    decide +kernel
  have hMin : ∀ p ∈ U, 2424833 ≤ p := by
    intro p hp
    simp only [U,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    all_goals decide +kernel
  have hMass : (1+5/(2424833 : ℚ))^U.card ≤ 2501/2500 := by
    rw [hCard]
    norm_num
  have hh := more_kernel_primes_of_lower hU (by decide +kernel) hMin hMass hThick
  exact Nat.succ_le_of_lt (by simpa only [hCard] using hh)

/-- The forced F11 seeds alone do not meet the thickness threshold. -/
theorem forced_F11_requires_additional_kernel_prime {n : ℕ} {S : Finset ℕ} (h : Branch n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hThick : 2501/2500 < ∏ z ∈ S, (1+5/(z : ℚ)))
    (ha : padicValNat 2 n % 4096 = 2048) : 5 ≤ S.card := by
  let U : Finset ℕ := {319489, 974849, 167988556341760475137, 3560841906445833920513}
  have hF := forced_F11 h ha
  have hU : U ⊆ S := by
    intro q hq
    simp only [U,mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact kernel_mem_of_forced_power hS prime_319489
        (by decide +kernel) (by decide +kernel) hF.1
    · exact kernel_mem_of_forced_power hS prime_974849
        (by decide +kernel) (by decide +kernel) hF.2.1
    · exact kernel_mem_of_forced_power hS prime_167988556341760475137
        (by decide +kernel) (by decide +kernel) hF.2.2.1
    · exact kernel_mem_of_forced_power hS prime_3560841906445833920513
        (by decide +kernel) (by decide +kernel) hF.2.2.2
  have hCard : U.card = 4 := by
    change ({319489, 974849, 167988556341760475137, 3560841906445833920513} : Finset ℕ).card = 4
    decide +kernel
  have hMin : ∀ p ∈ U, 319489 ≤ p := by
    intro p hp
    simp only [U,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    all_goals decide +kernel
  have hMass : (1+5/(319489 : ℚ))^U.card ≤ 2501/2500 := by
    rw [hCard]
    norm_num
  have hh := more_kernel_primes_of_lower hU (by decide +kernel) hMin hMass hThick
  exact Nat.succ_le_of_lt (by simpa only [hCard] using hh)

/-- The forced F12 seeds alone do not meet the thickness threshold. -/
theorem forced_F12_requires_additional_kernel_prime {n : ℕ} {S : Finset ℕ} (h : Branch n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hThick : 2501/2500 < ∏ z ∈ S, (1+5/(z : ℚ)))
    (ha : padicValNat 2 n % 8192 = 4096) : 7 ≤ S.card := by
  let U : Finset ℕ := {114689, 26017793, 63766529, 190274191361, 1256132134125569, 568630647535356955169033410940867804839360742060818433}
  have hF := forced_F12 h ha
  have hU : U ⊆ S := by
    intro q hq
    simp only [U,mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact kernel_mem_of_forced_power hS prime_114689
        (by decide +kernel) (by decide +kernel) hF.1
    · exact kernel_mem_of_forced_power hS prime_26017793
        (by decide +kernel) (by decide +kernel) hF.2.1
    · exact kernel_mem_of_forced_power hS prime_63766529
        (by decide +kernel) (by decide +kernel) hF.2.2.1
    · exact kernel_mem_of_forced_power hS prime_190274191361
        (by decide +kernel) (by decide +kernel) hF.2.2.2.1
    · exact kernel_mem_of_forced_power hS prime_1256132134125569
        (by decide +kernel) (by decide +kernel) hF.2.2.2.2.1
    · exact kernel_mem_of_forced_power hS prime_568630647535356955169033410940867804839360742060818433
        (by decide +kernel) (by decide +kernel) hF.2.2.2.2.2
  have hCard : U.card = 6 := by
    change ({114689, 26017793, 63766529, 190274191361, 1256132134125569, 568630647535356955169033410940867804839360742060818433} : Finset ℕ).card = 6
    decide +kernel
  have hMin : ∀ p ∈ U, 114689 ≤ p := by
    intro p hp
    simp only [U,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  have hMass : (1+5/(114689 : ℚ))^U.card ≤ 2501/2500 := by
    rw [hCard]
    norm_num
  have hh := more_kernel_primes_of_lower hU (by decide +kernel) hMin hMass hThick
  exact Nat.succ_le_of_lt (by simpa only [hCard] using hh)

/-- The forced F13 seeds alone do not meet the thickness threshold. -/
theorem forced_F13_requires_additional_kernel_prime {n : ℕ} {S : Finset ℕ} (h : Branch n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hThick : 2501/2500 < ∏ z ∈ S, (1+5/(z : ℚ)))
    (ha : padicValNat 2 n % 16384 = 8192) : 5 ≤ S.card := by
  let U : Finset ℕ := {2710954639361, 2663848877152141313, 3603109844542291969, 319546020820551643220672513}
  have hF := forced_F13 h ha
  have hU : U ⊆ S := by
    intro q hq
    simp only [U,mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact kernel_mem_of_forced_power hS prime_2710954639361
        (by decide +kernel) (by decide +kernel) hF.1
    · exact kernel_mem_of_forced_power hS prime_2663848877152141313
        (by decide +kernel) (by decide +kernel) hF.2.1
    · exact kernel_mem_of_forced_power hS prime_3603109844542291969
        (by decide +kernel) (by decide +kernel) hF.2.2.1
    · exact kernel_mem_of_forced_power hS prime_319546020820551643220672513
        (by decide +kernel) (by decide +kernel) hF.2.2.2
  have hCard : U.card = 4 := by
    change ({2710954639361, 2663848877152141313, 3603109844542291969, 319546020820551643220672513} : Finset ℕ).card = 4
    decide +kernel
  have hMin : ∀ p ∈ U, 2710954639361 ≤ p := by
    intro p hp
    simp only [U,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    all_goals decide +kernel
  have hMass : (1+5/(2710954639361 : ℚ))^U.card ≤ 2501/2500 := by
    rw [hCard]
    norm_num
  have hh := more_kernel_primes_of_lower hU (by decide +kernel) hMin hMass hThick
  exact Nat.succ_le_of_lt (by simpa only [hCard] using hh)

#print axioms thick_kernel_card_le_twenty
#print axioms seed_repetition_consumes_kernel_slots
#print axioms fermat_seed_supply_balance
#print axioms odd_supply_from_kernel_capacity
#print axioms forced_F9_odd_supply
#print axioms forced_F10_odd_supply
#print axioms forced_F9_requires_additional_kernel_prime
#print axioms forced_F11_requires_additional_kernel_prime
#print axioms forced_F12_requires_additional_kernel_prime
#print axioms forced_F13_requires_additional_kernel_prime

end Erdos1052FermatKernel
