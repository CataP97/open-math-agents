import SupplierCaps

/-! The septic balance with odd binary index divisible by nine. -/

namespace SepticNine

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1

lemma five_cost : (5+1 : ℕ).factorization 3 = 1 := by
  rw [show (5+1 : ℕ) = 2*3 by decide, Nat.factorization_mul (by decide) (by decide),
    Finsupp.add_apply, Nat.prime_two.factorization, Nat.prime_three.factorization]
  simp

lemma eleven_cost : (11+1 : ℕ).factorization 3 = 1 := by
  rw [show (11+1 : ℕ) = 2^2*3 by decide, Nat.factorization_mul (by decide) (by decide),
    Finsupp.add_apply, Nat.prime_two.factorization_pow, Nat.prime_three.factorization]
  simp

lemma seventeen_cost : (17+1 : ℕ).factorization 3 = 2 := by
  rw [show (17+1 : ℕ) = 2*3^2 by decide, Nat.factorization_mul (by decide) (by decide),
    Finsupp.add_apply, Nat.prime_two.factorization, Nat.prime_three.factorization_pow]
  simp

/-- A support with two ternary units and a binary source for 19 has abundance
at most 536870912/284502295, below 1.89. -/
theorem anchored_nine_bound {P : Finset ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ 3 < p) (ledger : Ledger P) (budget : ternary P ≤ 2)
    (no23 : 23 ∉ P) (p19 : 19 ∈ P) (unused19 : ∀ p ∈ P, ¬19 ∣ p+1) :
    (∏ p ∈ P, abundance p) ≤ 536870912/284502295 := by
  classical
  have p5 : 5 ∈ P := (label_facts (r := 5) ledger (by decide) (by decide)).1 19 p19 (by decide)
  have no17 : 17 ∉ P := by
    intro p17
    have sub : ({5,17} : Finset ℕ) ⊆ P := insert_subset p5 (singleton_subset_iff.mpr p17)
    have h := (sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p+1).factorization 3)
      sub (fun _ _ _ => Nat.zero_le _)).trans budget
    rw [sum_pair (by decide : (5 : ℕ) ≠ 17), five_cost, seventeen_cost] at h
    omega
  have cover (p : ℕ) (hp : p ∈ P) (h : p ∈ ({5,7,11,17,23,31,127} : Finset ℕ)) :
      p ∈ anchors P := by
    apply mem_filter.mpr
    refine ⟨?_, hp⟩
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · exact (no17 hp).elim
    · exact (no23 hp).elim
    · decide
    · decide
  have p5A := cover 5 p5 (by decide)
  have bound := anchored_product (supplierCap P) pr ledger budget (anchors_subset P)
    cover (fun _ h => supplier_cap_pos h)
    (fun _ h _ hp hd => supplier_cap pr ledger p19 unused19 h hp hd)
  have cap := anchor_product_cap ledger p5 p19
  have reduced : (∏ p ∈ P, abundance p) ≤
      ((24/19 : ℚ)*(96/77)*(256/243)*(96/95)*(if 11 ∈ P then 9/8 else 1)) *
        (2048/2047)*(24/23)^(2-ternary (anchors P)) := by
    exact bound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right cap (by norm_num)) (by positivity))
  by_cases p11 : 11 ∈ P
  · have p11A := cover 11 p11 (by decide)
    have sub : ({5,11} : Finset ℕ) ⊆ anchors P :=
      insert_subset p5A (singleton_subset_iff.mpr p11A)
    have h := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p+1).factorization 3)
      sub (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair (by decide : (5 : ℕ) ≠ 11), five_cost, eleven_cost] at h
    change 1+1 ≤ ternary (anchors P) at h
    rw [if_pos p11, show 2-ternary (anchors P)=0 by omega, pow_zero, mul_one] at reduced
    exact reduced.trans (by norm_num)
  · have h := single_le_sum (f := fun p : ℕ => (p+1).factorization 3)
      (fun _ _ => Nat.zero_le _) p5A
    rw [five_cost] at h
    change 1 ≤ ternary (anchors P) at h
    have pw : (24/23 : ℚ)^(2-ternary (anchors P)) ≤ 24/23 := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 24/23)
        (show 2-ternary (anchors P) ≤ 1 by omega)
    rw [if_neg p11] at reduced
    exact reduced.trans ((mul_le_mul_of_nonneg_left pw (by norm_num)).trans (by norm_num))

lemma odd_index_dvd {a d : ℕ} (odd : Odd a) (hd : d ∣ a) : 2^d+1 ∣ 2^a+1 := by
  obtain ⟨u, hu⟩ := hd
  have ud : u ∣ a := ⟨d, by rw [hu, Nat.mul_comm]⟩
  have ou := odd.of_dvd_nat ud
  rw [hu, pow_mul]
  simpa only [one_pow] using ou.nat_add_dvd_pow_add_pow (x := 2^d) (y := 1)

lemma ledger_from_balance {a : ℕ} {P : Finset ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (bal : (2^a+1)*128*(∏ p ∈ P, (p+1)) = 2^a*243*(∏ p ∈ P, p)) :
    Ledger P := by
  intro r hr
  have l := ResidualLedger.ordinary_budget pr bal hr
  omega

lemma binary_source {a r : ℕ} {P : Finset ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (bal : (2^a+1)*128*(∏ p ∈ P, (p+1)) = 2^a*243*(∏ p ∈ P, p))
    (rp : r.Prime) (r3 : 3 < r) (rd : r ∣ 2^a+1) :
    r ∈ P ∧ (∀ p ∈ P, ¬r ∣ p+1) := by
  have val := rp.factorization_pos_of_dvd (Nat.succ_ne_zero (2^a)) rd
  change 0 < (2^a+1).factorization r at val
  have src := ResidualLedger.ordinary_budget pr bal r3
  have rP : r ∈ P := by
    by_contra h
    rw [if_neg h] at src
    omega
  rw [if_pos rP] at src
  refine ⟨rP, fun p hp hd => ?_⟩
  have vp := rp.factorization_pos_of_dvd (Nat.succ_ne_zero p) hd
  change 0 < (p+1).factorization r at vp
  have low := single_le_sum (f := fun q : ℕ => (q+1).factorization r)
    (fun _ _ => Nat.zero_le _) hp
  omega

lemma balance_abundance_lower {a : ℕ} {P : Finset ℕ} (ha : 9 ≤ a)
    (pr : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (bal : (2^a+1)*128*(∏ p ∈ P, (p+1)) = 2^a*243*(∏ p ∈ P, p)) :
    (36/19 : ℚ) ≤ ∏ p ∈ P, abundance p := by
  let S : ℚ := ∏ p ∈ P, ((p : ℚ)+1)
  let K : ℚ := ∏ p ∈ P, (p : ℚ)
  let Z : ℚ := 2^a
  have pk : 0 < K := prod_pos fun p hp => by exact_mod_cast (pr p hp).1.pos
  have bound : (512 : ℚ) ≤ Z := by
    have x := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha
    norm_num at x
    exact x
  have h := congrArg (Nat.cast : ℕ → ℚ) bal
  push_cast at h
  change (Z+1)*128*S = Z*243*K at h
  have ratio : (∏ p ∈ P, abundance p) = (Z*243)/((Z+1)*128) := by
    simp only [abundance, prod_div_distrib]
    change S/K = _
    apply (div_eq_div_iff pk.ne' (by positivity)).mpr
    rw [mul_comm S]
    exact h
  rw [ratio]
  exact (le_div_iff₀ (by positivity)).mpr (by linarith only [bound])

/-- The exact stripped balance has no odd index divisible by nine. -/
theorem no_nine_balance {a : ℕ} {P : Finset ℕ} (odd : Odd a) (h9 : 9 ∣ a)
    (pr : ∀ p ∈ P, p.Prime ∧ 3 < p) (no23 : 23 ∉ P)
    (bal : (2^a+1)*128*(∏ p ∈ P, (p+1)) = 2^a*243*(∏ p ∈ P, p)) : False := by
  have seed := odd_index_dvd odd h9
  have v3 := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero (2^a))).mp
    ((show (3 : ℕ)^3 ∣ 2^9+1 by decide).trans seed)
  change 3 ≤ (2^a+1).factorization 3 at v3
  have t := ResidualLedger.odd_budget pr bal
  have b : ternary P ≤ 2 := by change _+ternary P=5 at t; omega
  obtain ⟨p19, unused19⟩ := binary_source pr bal (r := 19) (by decide) (by decide)
    ((show 19 ∣ 2^9+1 by decide).trans seed)
  have upper := anchored_nine_bound pr (ledger_from_balance pr bal) b no23 p19 unused19
  have lower := balance_abundance_lower (Nat.le_of_dvd odd.pos h9) pr bal
  exact (not_le_of_gt (by norm_num : (536870912/284502295 : ℚ) < 36/19)) (lower.trans upper)

/-- In the exact odd-exponent step, the septic index cannot be divisible by nine. -/
theorem septic_odd_not_nine {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (e : n.factorization 3 = 7) (odd : padicValNat 2 n % 2 = 1) :
    ¬ 9 ∣ padicValNat 2 n := by
  intro h9
  let a := padicValNat 2 n
  have ha : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have oa : Odd a := Nat.odd_iff.mpr odd
  obtain ⟨P, pr, _, _, no23, bal⟩ := FiveSevenCore.strip_7 hn hs ha oa.pos e
  exact no_nine_balance oa h9 pr no23 bal

end SepticNine

#print axioms SepticNine.anchored_nine_bound
#print axioms SepticNine.no_nine_balance
#print axioms SepticNine.septic_odd_not_nine
