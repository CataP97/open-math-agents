import DivisibleNine

/-! Extending the abundance bound to the two longer mandatory paths. -/

namespace SepticNine

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1

private lemma cost_683 : (683+1 : ℕ).factorization 3 = 2 := by
  rw [show (683+1 : ℕ) = 2^2*3^2*19 by decide, Nat.factorization_mul (by decide) (by decide),
    Nat.factorization_mul (by decide) (by decide),
    Finsupp.add_apply, Finsupp.add_apply, Nat.prime_two.factorization_pow,
    Nat.prime_three.factorization_pow, (show Nat.Prime 19 by decide).factorization]
  simp

/-- The mandatory 5-to-19 path still gives a gap when it continues through
683 and possibly through 2731. -/
theorem no_eleven_or_thirteen_balance {a : ℕ} {P : Finset ℕ} (odd : Odd a)
    (hd : 11 ∣ a ∨ 13 ∣ a) (pr : ∀ p ∈ P, p.Prime ∧ 3 < p) (no23 : 23 ∉ P)
    (bal : (2^a+1)*128*(∏ p ∈ P, (p+1)) = 2^a*243*(∏ p ∈ P, p)) : False := by
  classical
  have p19 : Nat.Prime 19 := by decide
  have p683 : Nat.Prime 683 := by norm_num
  have p2731 : Nat.Prime 2731 := by norm_num
  have ledger := ledger_from_balance pr bal
  have lab {r : ℕ} (rp : r.Prime) (r3 : 3 < r) := label_facts ledger rp r3
  have h683 := lab p683 (by decide)
  have h2731 := lab p2731 (by decide)
  have a9 : 9 ≤ a := by
    rcases hd with h11 | h13
    · exact (show 9 ≤ 11 by decide).trans (Nat.le_of_dvd odd.pos h11)
    · exact (show 9 ≤ 13 by decide).trans (Nat.le_of_dvd odd.pos h13)
  obtain ⟨m683, clear683, clear2731⟩ :
      683 ∈ P ∧ (∀ p ∈ P, p ≠ 2731 → ¬683 ∣ p+1) ∧ (∀ p ∈ P, ¬2731 ∣ p+1) := by
    rcases hd with h11 | h13
    · have seed := (show 683 ∣ 2^11+1 by decide).trans (odd_index_dvd odd h11)
      obtain ⟨m683, clear⟩ := binary_source pr bal p683 (by decide) seed
      have absent : 2731 ∉ P := fun h => clear _ h (by decide)
      exact ⟨m683, fun p hp _ => clear p hp, fun p hp h => absent (h2731.1 p hp h)⟩
    · have seed := (show 2731 ∣ 2^13+1 by decide).trans (odd_index_dvd odd h13)
      obtain ⟨m2731, clear⟩ := binary_source pr bal p2731 (by decide) seed
      have d : 683 ∣ 2731+1 := by decide
      refine ⟨h683.1 _ m2731 d, ?_, clear⟩
      exact fun p hp ne d' => ne (h683.2 p hp _ m2731 d' d)
  let C : Finset ℕ := {683,2731}
  let U := P \ C
  have up : U ⊆ P := sdiff_subset
  have uClear : ∀ r ∈ C, ∀ p ∈ U, ¬r ∣ p+1 := by
    intro r hr p hp
    simp only [C, mem_insert, mem_singleton] at hr
    rcases hr with rfl|rfl
    · exact clear683 p (up hp) (fun e => (mem_sdiff.mp hp).2 (e.symm ▸ (by decide : 2731 ∈ C)))
    · exact clear2731 p (up hp)
  have ledgerU : Ledger U := by
    intro r r3
    have le := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p+1).factorization r)
      up (fun _ _ _ => Nat.zero_le _)
    have full := le.trans (ledger r r3)
    by_cases h : r ∈ U
    · simpa only [if_pos h, if_pos (up h)] using full
    · by_cases hP : r ∈ P
      · have hC : r ∈ C := by
          by_contra g
          exact h (mem_sdiff.mpr ⟨hP, g⟩)
        have z : (∑ p ∈ U, (p+1).factorization r) = 0 :=
          sum_eq_zero fun p hp => Nat.factorization_eq_zero_of_not_dvd (uClear r hC p hp)
        simp [h, z]
      · simpa only [if_neg h, if_neg hP] using full
  have td : 3 ∣ 2^a+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
  have v3 := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero (2^a)) td
  change 0 < (2^a+1).factorization 3 at v3
  have t := ResidualLedger.odd_budget pr bal
  have tp : ternary P ≤ 4 := by change _+ternary P=5 at t; omega
  have tu : ternary U ≤ 2 := by
    have sub : ({683} : Finset ℕ) ⊆ P := singleton_subset_iff.mpr m683
    have us : U ⊆ P \ ({683} : Finset ℕ) := fun p hp => mem_sdiff.mpr
      ⟨up hp, fun h => (mem_sdiff.mp hp).2 (singleton_subset_iff.mpr (by decide : 683 ∈ C) h)⟩
    have cut := sum_sdiff sub (f := fun p : ℕ => (p+1).factorization 3)
    rw [sum_singleton, cost_683] at cut
    change _+2 = ternary P at cut
    have h := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p+1).factorization 3)
      us (fun _ _ _ => Nat.zero_le _)
    change ternary U ≤ _ at h
    omega
  have h19 := lab p19 (by decide)
  have d19 : 19 ∣ 683+1 := by decide
  have m19 : 19 ∈ U := mem_sdiff.mpr ⟨h19.1 683 m683 d19, by decide⟩
  have clear19 (p : ℕ) (hp : p ∈ U) : ¬19 ∣ p+1 := by
    intro dv
    have eq := h19.2 p (up hp) 683 m683 dv d19
    exact (mem_sdiff.mp hp).2 (eq.symm ▸ (by decide : 683 ∈ C))
  have cap := anchored_nine_bound (fun p hp => pr p (up hp)) ledgerU tu
    (fun h => no23 (up h)) m19 clear19
  have lost : P \ U ⊆ C := fun p hp => by
    obtain ⟨pP, nu⟩ := mem_sdiff.mp hp
    by_contra nc
    exact nu (mem_sdiff.mpr ⟨pP, nc⟩)
  have ccap : (∏ p ∈ P \ U, abundance p) ≤ ∏ p ∈ C, abundance p := by
    apply prod_le_prod_of_subset_of_one_le lost (fun p _ => abundance_nonneg p)
    intro p hp _
    simp only [C, mem_insert, mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num [abundance]
  have upper : (∏ p ∈ P, abundance p) < 36/19 := calc
    _ = (∏ p ∈ P \ U, abundance p)*(∏ p ∈ U, abundance p) := (prod_sdiff up).symm
    _ ≤ (∏ p ∈ C, abundance p)*(536870912/284502295) :=
      mul_le_mul ccap cap (prod_nonneg fun p _ => abundance_nonneg p)
        (prod_nonneg fun p _ => abundance_nonneg p)
    _ < _ := by norm_num [C, abundance, prod_pair]
  exact (not_lt_of_ge (balance_abundance_lower a9 pr bal)) upper

private lemma cost_support {P : Finset ℕ} (ledger : Ledger P) (m43 : 43 ∈ P) (m5419 : 5419 ∈ P) :
    ({5,11,17} : Finset ℕ) ⊆ P := by
  have lab {r : ℕ} (prime : r.Prime) (large : 3 < r) := (label_facts ledger prime large).1
  have m5 := lab (r := 5) (by decide) (by decide) 5419 m5419 (by decide)
  have m11 := lab (r := 11) (by decide) (by decide) 43 m43 (by decide)
  have m271 := lab (r := 271) (by norm_num) (by decide) 5419 m5419 (by decide)
  have m17 := lab (r := 17) (by decide) (by decide) 271 m271 (by decide)
  exact insert_subset m5 (insert_subset m11 (singleton_subset_iff.mpr m17))

private lemma common_cost :
    (∑ p ∈ ({5,11,17} : Finset ℕ), (p+1).factorization 3) = 4 := by
  rw [sum_insert (by decide : (5 : ℕ) ∉ ({11,17} : Finset ℕ)),
    sum_pair (by decide : (11 : ℕ) ≠ 17), five_cost, eleven_cost, seventeen_cost]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma prime_2796203 : Nat.Prime 2796203 := by norm_num

/-- Indices divisible by 21 or 23 exceed the ternary budget of the exact balance. -/
theorem no_twentyone_or_twentythree_balance {a : ℕ} {P : Finset ℕ} (odd : Odd a)
    (hd : 21 ∣ a ∨ 23 ∣ a) (pr : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (bal : (2^a+1)*128*(∏ p ∈ P, (p+1)) = 2^a*243*(∏ p ∈ P, p)) : False := by
  classical
  have ld := ledger_from_balance pr bal
  have budget := ResidualLedger.odd_budget pr bal
  change (2^a+1).factorization 3+ternary P=5 at budget
  have p43 : Nat.Prime 43 := by decide
  have p5419 : Nat.Prime 5419 := by norm_num
  rcases hd with d21 | d23
  · have seed := odd_index_dvd odd d21
    obtain ⟨m43, _⟩ := binary_source pr bal p43 (by decide)
      ((show 43 ∣ 2^21+1 by decide).trans seed)
    obtain ⟨m5419, _⟩ := binary_source pr bal p5419 (by decide)
      ((show 5419 ∣ 2^21+1 by decide).trans seed)
    have v := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero (2^a))).mp
      ((show (3 : ℕ)^2 ∣ 2^21+1 by decide).trans seed)
    change 2 ≤ (2^a+1).factorization 3 at v
    have c := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p+1).factorization 3)
      (cost_support ld m43 m5419) (fun _ _ _ => Nat.zero_le _)
    rw [common_cost] at c
    change 4 ≤ ternary P at c
    omega
  · have seed := odd_index_dvd odd d23
    obtain ⟨mBig, _⟩ := binary_source pr bal prime_2796203 (by decide)
      ((show 2796203 ∣ 2^23+1 by decide).trans seed)
    have m43 := (label_facts ld p43 (by decide)).1 _ mBig (by decide)
    have m5419 := (label_facts ld p5419 (by decide)).1 _ mBig (by decide)
    have sub : insert 2796203 ({5,11,17} : Finset ℕ) ⊆ P :=
      insert_subset mBig (cost_support ld m43 m5419)
    have c := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p+1).factorization 3)
      sub (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by decide : (2796203 : ℕ) ∉ ({5,11,17} : Finset ℕ)), common_cost] at c
    change (2796203+1 : ℕ).factorization 3+4 ≤ ternary P at c
    have x := Nat.prime_three.factorization_pos_of_dvd (by decide : (2796203+1 : ℕ) ≠ 0)
      (by decide : 3 ∣ 2796203+1)
    change 0 < (2796203+1 : ℕ).factorization 3 at x
    have v := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero (2^a))
      ((show 3 ∣ 2^23+1 by decide).trans seed)
    change 0 < (2^a+1).factorization 3 at v
    omega

/-- The binary index in the odd septic case avoids five additional divisors. -/
theorem septic_odd_divisor_exclusions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (e : n.factorization 3 = 7) (odd : padicValNat 2 n % 2 = 1) :
    ¬ ((9 ∣ padicValNat 2 n) ∨ (11 ∣ padicValNat 2 n ∨ 13 ∣ padicValNat 2 n) ∨
      (21 ∣ padicValNat 2 n ∨ 23 ∣ padicValNat 2 n)) := by
  intro hd
  let a := padicValNat 2 n
  have ha : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have oa : Odd a := Nat.odd_iff.mpr odd
  obtain ⟨P, pr, _, _, no23, bal⟩ := FiveSevenCore.strip_7 hn hs ha oa.pos e
  rcases hd with h9 | h | h
  · exact no_nine_balance oa h9 pr no23 bal
  · exact no_eleven_or_thirteen_balance oa h pr no23 bal
  · exact no_twentyone_or_twentythree_balance oa h pr bal

end SepticNine

#print axioms SepticNine.no_eleven_or_thirteen_balance
#print axioms SepticNine.no_twentyone_or_twentythree_balance
#print axioms SepticNine.septic_odd_divisor_exclusions
