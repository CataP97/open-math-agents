import UnitaryBalance

/-!
# Additional forbidden periods in the exponent-128 branch
-/

open scoped BigOperators

namespace Erdos1052Fermat128

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.Erdos1052H2H1
  (component_dvd lift_odd_dvd)

def smallCore : Finset ℕ := {2, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423}

private theorem absent {n p : ℕ} (hcore : ∀ z, z.Prime → z ∣ n → z < 40422 → z ∈ smallCore)
    (hp : p.Prime) (hlt : p < 40422) (hnot : p ∉ smallCore) :
    ¬ p ∣ n :=
  fun hd => hnot (hcore p hp hd hlt)

private theorem powF128 : ∃ r, (128 : ℕ) = 2 ^ r := ⟨7, rfl⟩
private theorem powTwo16 : ∃ r, (16 : ℕ) = 2 ^ r := ⟨4, rfl⟩

private theorem hit_a95 : 12161 ∣ (2 : ℕ) ^ (16 * 95) + 1 := by
  rw [show (16 * 95 : ℕ) = 1520 by decide]
  exact modular_dvd (p := 12161) (b := 2) (e := 1520) (by reduce_mod_char)
private theorem hit_a185 : 35521 ∣ (2 : ℕ) ^ (16 * 185) + 1 := by
  rw [show (16 * 185 : ℕ) = 2960 by decide]
  exact modular_dvd (p := 35521) (b := 2) (e := 2960) (by reduce_mod_char)
private theorem hit_a229 : 14657 ∣ (2 : ℕ) ^ (16 * 229) + 1 := by
  rw [show (16 * 229 : ℕ) = 3664 by decide]
  exact modular_dvd (p := 14657) (b := 2) (e := 3664) (by reduce_mod_char)
private theorem hit_a439 : 28097 ∣ (2 : ℕ) ^ (16 * 439) + 1 := by
  rw [show (16 * 439 : ℕ) = 7024 by decide]
  exact modular_dvd (p := 28097) (b := 2) (e := 7024) (by reduce_mod_char)
private theorem hit_a463 : 29633 ∣ (2 : ℕ) ^ (16 * 463) + 1 := by
  rw [show (16 * 463 : ℕ) = 7408 by decide]
  exact modular_dvd (p := 29633) (b := 2) (e := 7408) (by reduce_mod_char)
private theorem hit_a565 : 36161 ∣ (2 : ℕ) ^ (16 * 565) + 1 := by
  rw [show (16 * 565 : ℕ) = 9040 by decide]
  exact modular_dvd (p := 36161) (b := 2) (e := 9040) (by reduce_mod_char)
private theorem hit_a577 : 36929 ∣ (2 : ℕ) ^ (16 * 577) + 1 := by
  rw [show (16 * 577 : ℕ) = 9232 by decide]
  exact modular_dvd (p := 36929) (b := 2) (e := 9232) (by reduce_mod_char)

theorem extra_binary_periods {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 32 = 16)
    (hcore : ∀ z, z.Prime → z ∣ n → z < 40422 → z ∈ smallCore) :
    ∀ d ∈ ({95, 185, 229, 439, 463, 565, 577} : Finset ℕ), ¬ d ∣ padicValNat 2 n := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  rw [← Nat.factorization_def n Nat.prime_two] at ha ⊢
  have one {p d : ℕ} (hd : d % 2 = 1) (hp : p.Prime) (hp2 : p ≠ 2)
      (small : p < 40422) (no : p ∉ smallCore) (hit : p ∣ (2 : ℕ) ^ (16 * d) + 1) :
      ¬ d ∣ n.factorization 2 :=
    forbid_period hn Nat.prime_two h2 powTwo16 ha hd hp hp2 hit (absent hcore hp small no)
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one (by decide) (by norm_num) (by decide) (by decide) (by decide) hit_a95
  · exact one (by decide) (by norm_num) (by decide) (by decide) (by decide) hit_a185
  · exact one (by decide) (by norm_num) (by decide) (by decide) (by decide) hit_a229
  · exact one (by decide) (by norm_num) (by decide) (by decide) (by decide) hit_a439
  · exact one (by decide) (by norm_num) (by decide) (by decide) (by decide) hit_a463
  · exact one (by decide) (by norm_num) (by decide) (by decide) (by decide) hit_a565
  · exact one (by decide) (by norm_num) (by decide) (by decide) (by decide) hit_a577

private theorem hit_e157 : 40193 ∣ (65537 : ℕ) ^ (128 * 157) + 1 := by
  rw [show (128 * 157 : ℕ) = 20096 by decide]
  exact modular_dvd (p := 40193) (b := 65537) (e := 20096) (by reduce_mod_char)

theorem extra_F_period_157 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hF : 65537 ∣ n) (he : n.factorization 65537 % 256 = 128)
    (hcore : ∀ z, z.Prime → z ∣ n → z < 40422 → z ∈ smallCore) :
    ¬ 157 ∣ n.factorization 65537 :=
  forbid_period hn prime_F hF powF128 he (by decide) (by norm_num) (by decide) hit_e157
    (absent hcore (by norm_num) (by decide) (by decide))

private theorem hit_e19_a : 43777 ∣ (65537 : ℕ) ^ (128 * 19) + 1 := by
  rw [show (128 * 19 : ℕ) = 2432 by decide]
  exact modular_dvd (p := 43777) (b := 65537) (e := 2432) (by reduce_mod_char)
private theorem hit_e19_b : 136193 ∣ (65537 : ℕ) ^ (128 * 19) + 1 := by
  rw [show (128 * 19 : ℕ) = 2432 by decide]
  exact modular_dvd (p := 136193) (b := 65537) (e := 2432) (by reduce_mod_char)

private theorem repeated_by_core {n p q r : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 25000 ≤ z)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpd : p ∣ n) (hp_small : p < 25000)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqd : q ∣ n) (hpq : p ≠ q)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr_small : r < 25000)
    (hpSup : r ∣ p + 1) (hqSup : r ∣ q + 1) : q ∈ S := by
  have p_not : p ∉ S := fun hm => (not_le_of_gt hp_small) (hge p hm)
  have r_not : r ∉ S := fun hm => (not_le_of_gt hr_small) (hge r hm)
  exact repeated_due_to_fixed_supplier hn hS hp hpd (exponent_one hn.2.ne' hS hp hp2 hpd p_not)
    hq hq2 hqd hpq hr hr2 r_not hpSup hqSup

private theorem cost_at_least_one (z : ℕ) : (1 : ℚ) ≤ 1 + 5 / (z : ℚ) :=
  le_add_of_nonneg_right (div_nonneg (by norm_num) (Nat.cast_nonneg z))

set_option maxRecDepth 8000 in
theorem extra_F_period_19 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hF : 65537 ∈ S) (he : n.factorization 65537 % 256 = 128)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) (hge : ∀ z ∈ S, 25000 ≤ z)
    (hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    (h223 : 223 ∣ n) (h5 : 5 ∣ n) :
    ¬ 19 ∣ n.factorization 65537 := by
  intro hd
  have hFn := (dvd_pow_self 65537 (by decide : 2 ≠ 0)).trans ((hS _).mp hF).2.2
  have p1 : Nat.Prime 43777 := by norm_num
  have p2 : Nat.Prime 136193 := by norm_num
  have h1 := period_divisor hn prime_F hFn powF128 he (by decide) p1 (by decide) hit_e19_a hd
  have h2 := period_divisor hn prime_F hFn powF128 he (by decide) p2 (by decide) hit_e19_b hd
  have t1 := repeated_by_core (r := 7) hn hS hge (by norm_num) (by decide) h223 (by decide)
    p1 (by decide) h1 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have t2 := repeated_by_core (r := 3) hn hS hge (by norm_num) (by decide) h5 (by decide)
    p2 (by decide) h2 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  let T : Finset ℕ := {43777, 65537, 136193}
  have hT : T ⊆ S := by
    intro z hz
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact t1
    · exact hF
    · exact t2
  have sub : ∏ z ∈ T, (1 + 5 / (z : ℚ)) ≤ ∏ z ∈ S, (1 + 5 / (z : ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le (f := fun z : ℕ => (1 : ℚ) + 5 / (z : ℚ))
      hT (fun z _ => zero_le_one.trans (cost_at_least_one z))
      (fun z _ _ => cost_at_least_one z)
  have overflow : (5001 / 5000 : ℚ) < ∏ z ∈ T, (1 + 5 / (z : ℚ)) := by
    norm_num [T, Finset.prod_insert]
  exact (not_lt_of_ge (sub.trans hthin)) overflow

#print axioms extra_binary_periods
#print axioms extra_F_period_157
#print axioms extra_F_period_19

end Erdos1052Fermat128
