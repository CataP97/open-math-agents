import Mathlib

namespace Erdos1052Fermat128

theorem prime_F : Nat.Prime 65537 := by norm_num

-- Lucas witness 29 and the factor list also appear in proxical's PR #51039.
theorem prime_Q : Nat.Prime 14379237889 := by
  refine lucas_primality 14379237889 (29 : ZMod 14379237889) (by reduce_mod_char)
    (fun q hq hd => ?_)
  rw [show 14379237889 - 1 = [2^9, 3^1, 23^1, 191^1, 2131^1].prod by decide] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^7189618944 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^4793079296 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^625184256 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 191)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^75283968 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2131)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^6747648 ≠ 1
    reduce_mod_char
    decide

theorem modular_dvd {p b e : ℕ} (h : (b : ZMod p) ^ e + 1 = 0) : p ∣ b ^ e + 1 :=
  (ZMod.natCast_eq_zero_iff _ _).mp (by simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using h)

theorem modular_not_dvd {p b e : ℕ} (h : (b : ZMod p) ^ e + 1 ≠ 0) :
    ¬ p ∣ b ^ e + 1 := by
  intro hd
  apply h
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using
    (ZMod.natCast_eq_zero_iff _ p).mpr hd

private theorem F_to_Q_modular : (65537 : ZMod 14379237889) ^ 128 + 1 = 0 := by
  reduce_mod_char

private theorem F_to_Q_squared_modular :
    (65537 : ZMod 206762482268453176321) ^ 128 + 1 ≠ 0 := by
  reduce_mod_char
  decide

private theorem Q_to_F_modular : (14379237889 : ZMod 65537) ^ 4096 + 1 = 0 := by
  reduce_mod_char

private theorem Q_to_F_squared_modular :
    (14379237889 : ZMod 4295098369) ^ 4096 + 1 ≠ 0 := by
  reduce_mod_char
  decide

theorem Q_dvd_F_component : 14379237889 ∣ 65537 ^ 128 + 1 :=
  modular_dvd F_to_Q_modular

private theorem fact_one {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hd : p ∣ n) (hn2 : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  have lo := hp.factorization_pos_of_dvd hn hd
  have hi : ¬ 2 ≤ n.factorization p := fun h => hn2 ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  omega

theorem base_F_to_Q : (65537 ^ 128 + 1).factorization 14379237889 = 1 := by
  apply fact_one prime_Q (Nat.succ_ne_zero _) Q_dvd_F_component
  rw [show (14379237889 : ℕ) ^ 2 = 206762482268453176321 by norm_num]
  exact modular_not_dvd F_to_Q_squared_modular

private theorem F_dvd_Q_component : 65537 ∣ (14379237889 : ℕ) ^ 4096 + 1 :=
  modular_dvd (p := 65537) (b := 14379237889) (e := 4096) Q_to_F_modular

private theorem F_squared_not_dvd_Q_component : ¬ (65537 : ℕ) ^ 2 ∣ (14379237889 : ℕ) ^ 4096 + 1 := by
  rw [show (65537 : ℕ) ^ 2 = 4295098369 by norm_num]
  exact modular_not_dvd (p := 4295098369) (b := 14379237889) (e := 4096) Q_to_F_squared_modular

private theorem fact_one_add_one {p t : ℕ} (hp : p.Prime)
    (hd : p ∣ t + 1) (hn2 : ¬ p ^ 2 ∣ t + 1) : (t + 1).factorization p = 1 :=
  fact_one (n := t + 1) hp (by omega) hd hn2

theorem base_Q_to_F : (14379237889 ^ 4096 + 1).factorization 65537 = 1 :=
  fact_one_add_one (p := 65537) (t := (14379237889 : ℕ) ^ 4096)
    prime_F F_dvd_Q_component F_squared_not_dvd_Q_component

private theorem Qpow8192 : (14379237889 : ZMod 65537) ^ 8192 = 1 := by
  reduce_mod_char

private theorem Qpow4096_ne : (14379237889 : ZMod 65537) ^ 4096 ≠ 1 := by
  reduce_mod_char
  decide

theorem Q_order_F : orderOf (14379237889 : ZMod 65537) = 8192 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide : 0 < (8192 : ℕ)) Qpow8192
  intro p hp hd
  change p ∣ 2 ^ 13 at hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
  exact Qpow4096_ne

theorem Q_to_F_iff (D : ℕ) : 65537 ∣ 14379237889 ^ D + 1 ↔ D % 8192 = 4096 := by
  have fin : IsOfFinOrder (14379237889 : ZMod 65537) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨8192, by decide, Qpow8192⟩
  have hmod := fin.pow_inj_mod (n := D) (m := 4096)
  rw [Q_order_F] at hmod
  change ((14379237889 : ZMod 65537) ^ D = (14379237889 : ZMod 65537) ^ 4096 ↔ _) at hmod
  constructor
  · intro hd
    have h := (ZMod.natCast_eq_zero_iff _ 65537).mpr hd
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
    exact hmod.mp (add_right_cancel (h.trans Q_to_F_modular.symm))
  · intro he
    apply modular_dvd
    change (14379237889 : ZMod 65537) ^ D + 1 = 0
    rw [hmod.mpr he]
    exact Q_to_F_modular

private theorem Q_odd_period : (2 : ZMod 14379237889) ^ 28084449 = 1 := by
  reduce_mod_char

private theorem Q_neg_ne_one : (-1 : ZMod 14379237889) ≠ 1 := by
  reduce_mod_char
  decide

private theorem not_dvd_with_odd_period {p b t : ℕ}
    (odd : Odd t) (period : (b : ZMod p) ^ t = 1) (hne : (-1 : ZMod p) ≠ 1)
    (a : ℕ) : ¬ p ∣ b ^ a + 1 := by
  apply modular_not_dvd
  intro h
  have hm : (b : ZMod p) ^ a = -1 := by linear_combination h
  have ht : ((b : ZMod p) ^ a) ^ t = 1 := by
    rw [← pow_mul, Nat.mul_comm a t, pow_mul, period, one_pow]
  rw [hm, odd.neg_pow, one_pow] at ht
  exact hne ht

theorem Q_not_from_two (a : ℕ) : ¬ 14379237889 ∣ 2 ^ a + 1 :=
  not_dvd_with_odd_period (p := 14379237889) (b := 2) (t := 28084449)
    ⟨14042224, rfl⟩ Q_odd_period Q_neg_ne_one a

/-- With an odd multiplier of d, a simple local seed acquires exactly
the valuation of the multiplier. Here p does not divide d. -/
theorem lift_valuation {p b d e : ℕ} (hp : p.Prime) (hpo : Odd p)
    (hseed : (b ^ d + 1).factorization p = 1) (hnd : ¬ p ∣ d)
    (hmod : e % (2 * d) = d) :
    (b ^ e + 1).factorization p = 1 + padicValNat p e := by
  let : Fact p.Prime := ⟨hp⟩
  let k := 2 * (e / (2 * d)) + 1
  have hk : Odd k := ⟨e / (2 * d), rfl⟩
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => hnd (h ▸ dvd_zero p)
  have he : e = d * k := by
    have hh := Nat.div_add_mod e (2 * d)
    rw [hmod] at hh
    dsimp [k]
    nlinarith only [hh]
  have hseed_dvd : p ∣ b ^ d + 1 := Nat.dvd_of_factorization_pos (by omega)
  have hpnd : ¬ p ∣ b ^ d := fun h =>
    hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right h).mp hseed_dvd))
  have valuation := padicValNat.pow_add_pow (p := p) (x := b ^ d) (y := 1)
    hpo hseed_dvd hpnd hk
  rw [one_pow] at valuation
  rw [Nat.factorization_def _ hp] at hseed ⊢
  have hk_ne : k ≠ 0 := by dsimp [k]; omega
  calc
    _ = padicValNat p ((b ^ d) ^ k + 1) := by rw [← pow_mul, ← he]
    _ = padicValNat p (b ^ d + 1) + padicValNat p k := valuation
    _ = 1 + padicValNat p e := by
      rw [he, padicValNat.mul hd.ne' hk_ne, padicValNat.eq_zero_of_not_dvd hnd, zero_add, hseed]

theorem F_to_Q_valuation {E : ℕ} (he : E % 256 = 128) :
    (65537 ^ E + 1).factorization 14379237889 = 1 + padicValNat 14379237889 E :=
  lift_valuation (d := 128) prime_Q (by decide) base_F_to_Q (by decide) he

theorem Q_to_F_valuation (D : ℕ) :
    (14379237889 ^ D + 1).factorization 65537 =
      if D % 8192 = 4096 then 1 + padicValNat 65537 D else 0 := by
  split_ifs with hd
  · exact lift_valuation (d := 4096) prime_F (by decide) base_Q_to_F (by decide) hd
  · exact Nat.factorization_eq_zero_of_not_dvd (mt (Q_to_F_iff D).mp hd)

theorem two_to_F_valuation {a : ℕ} (ha : a % 32 = 16) :
    (2 ^ a + 1).factorization 65537 = 1 + padicValNat 65537 a := by
  refine lift_valuation (d := 16) prime_F (by decide) ?_ (by decide) ha
  rw [show (2 : ℕ) ^ 16 + 1 = 65537 by decide, Nat.factorization_def _ prime_F]
  let : Fact (Nat.Prime 65537) := ⟨prime_F⟩
  exact padicValNat_self

/-- Subtract a fixed lower bound from an integer much smaller than the prime.
The leftover bounds the p-adic valuation. -/
theorem val_gap {p t k : ℕ} (hp : p.Prime) (hkp : k < p) (hk : k ≤ t) :
    padicValNat p t + k ≤ t := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases h : p < t
  · have bound : padicValNat p t + p ≤ t := padicValNat_add_le_self h
    omega
  · by_cases he : t = p
    · rw [he, padicValNat_self]
      omega
    · by_cases hz : t = 0
      · simp_all
      · have nd : ¬ p ∣ t := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
        rw [padicValNat.eq_zero_of_not_dvd nd]
        omega

theorem Q_to_F_gap {D : ℕ} (hD : 16 ≤ D) :
    (14379237889 ^ D + 1).factorization 65537 + 16 ≤ D := by
  rw [Q_to_F_valuation]
  split_ifs with hd
  · have hlo : 17 ≤ D := by omega
    have := val_gap prime_F (k := 17) (by decide) hlo
    omega
  · simpa using hD

/-- Joint accounting for the two repeated components. X and Y denote the
contributions from odd components other than 65537 and 14379237889. -/
theorem joint_external_supply {a E D X Y k : ℕ}
    (hD : 16 ≤ D) (hk : k ≤ E) (hk' : k < 14379237889)
    (eqF : E = 1 + padicValNat 65537 a +
      (14379237889 ^ D + 1).factorization 65537 + X)
    (eqQ : D = 1 + padicValNat 14379237889 E + Y) :
    k + 14 ≤ padicValNat 65537 a + X + Y := by
  have hval := val_gap prime_Q hk' hk
  have hs := Q_to_F_gap hD
  omega

#print axioms prime_F
#print axioms prime_Q
#print axioms base_F_to_Q
#print axioms base_Q_to_F
#print axioms Q_order_F
#print axioms Q_to_F_iff
#print axioms Q_not_from_two
#print axioms lift_valuation
#print axioms F_to_Q_valuation
#print axioms Q_to_F_valuation
#print axioms two_to_F_valuation
#print axioms joint_external_supply

end Erdos1052Fermat128
