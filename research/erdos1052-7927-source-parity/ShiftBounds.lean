import Mathlib

namespace Erdos1052Source7927

/-- All small prime divisors of a component that can supply 7927. -/
def Permitted (n : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → r ∣ n → r < 1899 → r = 2 ∨ r = 19 ∨ r = 1783

private theorem smallOddCofactor {m : ℕ} (hOdd : Odd m) (hbound : m < 1899)
    (hsmall : Permitted m) (hsq : ¬ 19 ^ 2 ∣ m) :
    m = 1 ∨ m = 19 ∨ m = 1783 := by
  by_cases hm1 : m = 1
  · exact Or.inl hm1
  have hprime := Nat.minFac_prime hm1
  have hdiv := Nat.minFac_dvd m
  have hlt := (Nat.le_of_dvd hOdd.pos hdiv).trans_lt hbound
  rcases hsmall _ hprime hdiv hlt with h2 | h19 | h1783
  · exact False.elim ((Nat.not_even_iff_odd.mpr hOdd) (even_iff_two_dvd.mpr (h2 ▸ hdiv)))
  · have hdiv19 : 19 ∣ m := h19 ▸ hdiv
    obtain ⟨k, hk⟩ := hdiv19
    by_cases hk1 : k = 1
    · exact Or.inr (Or.inl (by simpa [hk1] using hk))
    have hkm : k ∣ m := ⟨19, hk.trans (Nat.mul_comm _ _)⟩
    have hkp : 0 < k := by have := hOdd.pos; omega
    have hklt : k < 100 := by omega
    have hpk := Nat.minFac_prime hk1
    have hdk := Nat.minFac_dvd k
    have hlt := (Nat.le_of_dvd hkp hdk).trans_lt hklt
    rcases hsmall _ hpk (hdk.trans hkm) (hlt.trans (by decide)) with h2 | h19 | h1783
    · exact False.elim ((Nat.not_even_iff_odd.mpr hOdd)
        (even_iff_two_dvd.mpr (h2 ▸ (hdk.trans hkm))))
    · have h19k : 19 ∣ k := h19 ▸ hdk
      exact False.elim (hsq (by simpa only [hk, pow_two] using mul_dvd_mul_left 19 h19k))
    · omega
  · have hd : 1783 ∣ m := h1783 ▸ hdiv
    obtain ⟨k, hk⟩ := hd
    have hpos := hOdd.pos
    exact Or.inr (Or.inr (by omega))

private def cofactor (i : Fin 3) : ℕ := #[1, 19, 1783][i.val]!
private def smallDivisor (i : Fin 6) : ℕ := #[83, 5, 29, 1367, 7, 13][i.val]!

private theorem smallShiftRows :
    ∀ t : Fin 12, ∀ i : Fin 3, t.val % 2 = 1 →
      let q := 2 ^ t.val * 7927 * cofactor i - 1
      q < 30106745 →
      q = 19278463 ∨ ∃ j : Fin 6,
        2 ≤ smallDivisor j ∧ smallDivisor j < q ∧ smallDivisor j ∣ q := by
  decide +kernel

/-- Below the first possible free odd cofactor, the only admissible shift is the joint
supplier (19278463 + 1 = 2^7 \cdot 19 \cdot 7927). -/
theorem shift_floor {q : ℕ} (hq : q.Prime) (hres : q % 6 = 1)
    (hd : 7927 ∣ q + 1) (ha : Permitted (q + 1)) (hsq : ¬ 19 ^ 2 ∣ q + 1) :
    19278463 ≤ q ∧ (q < 30106745 → q = 19278463) := by
  by_cases hcap : q < 30106745
  · have h2 : 2 ∣ q + 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hd' : (2 * 7927) ∣ q + 1 :=
      (by decide : Nat.Coprime 2 7927).mul_dvd_of_dvd_of_dvd h2 hd
    obtain ⟨j, hj⟩ := hd'
    have hj0 : j ≠ 0 := by omega
    obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hj0
    let t := e + 1
    have hfact : q + 1 = 2 ^ t * 7927 * m := by
      dsimp only [t]
      rw [hj, pow_succ]
      ac_rfl
    have hmdiv : m ∣ q + 1 := ⟨2 ^ t * 7927, hfact.trans (Nat.mul_comm _ _)⟩
    have ht2 : 2 ≤ 2 ^ t := by
      simpa only [pow_one] using
        (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ t by omega))
    have hmle : (2 * 7927) * m ≤ q + 1 := by
      rw [hfact]
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (7927 * m) ht2
    have hmlt : m < 1899 := by omega
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, cofactor i = m := by
      have h := smallOddCofactor hm hmlt (fun r hr hdr hrlt => ha r hr (hdr.trans hmdiv) hrlt)
        (fun hs => hsq (hs.trans hmdiv))
      rcases h with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    have hm3 : m % 3 = 1 := by
      rw [← hi]
      fin_cases i <;> decide
    have ht12 : t < 12 := by
      by_contra hnot
      have hle : 2 ^ 12 * 7927 ≤ q + 1 := calc
        _ ≤ 2 ^ t * 7927 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ ≤ (2 ^ t * 7927) * m := Nat.le_mul_of_pos_right _ hm.pos
        _ = q + 1 := hfact.symm
      norm_num at hle
      omega
    have htOdd : t % 2 = 1 := by
      have hmod := congrArg (fun s : ℕ => s % 3) hfact
      change (q + 1) % 3 = (2 ^ t * 7927 * m) % 3 at hmod
      rw [Nat.mul_mod (2 ^ t * 7927) m 3, hm3, mul_one, Nat.mod_mod,
        Nat.mul_mod (2 ^ t) 7927 3, show (7927 : ℕ) % 3 = 1 by decide, mul_one, Nat.mod_mod] at hmod
      by_contra hnot
      obtain ⟨k, hk⟩ := Nat.even_iff.mpr (show t % 2 = 0 by omega)
      rw [hk, ← two_mul, pow_mul, show (2 : ℕ)^2 = 4 by decide] at hmod
      have hh : 4 ^ k % 3 = (1 ^ k) % 3 := (show (4 : ℕ) ≡ 1 [MOD 3] by decide).pow k
      rw [one_pow] at hh
      omega
    have hqval : 2 ^ t * 7927 * cofactor i - 1 = q := by
      rw [hi, ← hfact]
      omega
    have hrow := smallShiftRows ⟨t, ht12⟩ i htOdd
    change (2 ^ t * 7927 * cofactor i - 1 < 30106745 →
      2 ^ t * 7927 * cofactor i - 1 = 19278463 ∨
      ∃ j : Fin 6, 2 ≤ smallDivisor j ∧ smallDivisor j < 2 ^ t * 7927 * cofactor i - 1 ∧
      smallDivisor j ∣ 2 ^ t * 7927 * cofactor i - 1) at hrow
    rw [hqval] at hrow
    rcases hrow hcap with heq | ⟨_, hd2, hdq, hdiv⟩
    · exact ⟨heq.ge, fun _ => heq⟩
    · exact False.elim (Nat.not_prime_of_dvd_of_lt hdiv hd2 hdq hq)
  · exact ⟨by omega, fun h => False.elim (hcap h)⟩

#print axioms shift_floor

end Erdos1052Source7927
