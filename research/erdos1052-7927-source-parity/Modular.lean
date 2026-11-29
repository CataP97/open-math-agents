import Mathlib

namespace Erdos1052Source7927

private instance : Fact (Nat.Prime 7927) := ⟨by norm_num⟩

private theorem cast_pow_eq_neg_one {z e : ℕ} (hd : 7927 ∣ z ^ e + 1) :
    (z : ZMod 7927) ^ e = -1 := by
  have h : ((z ^ e + 1 : ℕ) : ZMod 7927) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h
  exact eq_neg_of_add_eq_zero_left h

theorem seed_excluded (a : ℕ) : ¬ 7927 ∣ 2 ^ a + 1 := by
  intro hd
  have h : (2 : ZMod 7927) ^ a = -1 := by
    simpa only [Nat.cast_ofNat] using cast_pow_eq_neg_one hd
  have horder : (2 : ZMod 7927) ^ 1321 = 1 := by decide +kernel
  have hodd : Odd (1321 : ℕ) := by decide
  have hpow : ((2 : ZMod 7927) ^ a) ^ 1321 = 1 := by
    rw [← pow_mul, Nat.mul_comm a, pow_mul, horder, one_pow]
  rw [h, hodd.neg_one_pow] at hpow
  exact (by decide : (-1 : ZMod 7927) ≠ 1) hpow

theorem exponent_odd {z e : ℕ} (hd : 7927 ∣ z ^ e + 1) : Odd e := by
  have h := cast_pow_eq_neg_one hd
  by_contra hnot
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hnot
  let y : ZMod 7927 := (z : ZMod 7927) ^ k
  have hy : y ^ 2 = -1 := by
    rw [show y = (z : ZMod 7927) ^ k from rfl, ← pow_mul, show k * 2 = e by omega]
    exact h
  have hy0 : y ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hy
    exact (by decide : (0 : ZMod 7927) ≠ -1) hy
  have hf : y ^ (7927 - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy0
  have hodd : Odd (3963 : ℕ) := by decide
  rw [show (7927 - 1 : ℕ) = 2 * 3963 by decide, pow_mul, hy, hodd.neg_one_pow] at hf
  exact (by decide : (-1 : ZMod 7927) ≠ 1) hf

private theorem root_order {z e : ℕ} (hd : 7927 ∣ z ^ e + 1)
    (hl : ¬ 1321 ∣ e) :
    orderOf (-(z : ZMod 7927)) ∣ e ∧ orderOf (-(z : ZMod 7927)) ∣ 3 := by
  let x : ZMod 7927 := -(z : ZMod 7927)
  let d := orderOf x
  have he : Odd e := exponent_odd hd
  have hx : x ^ e = 1 := by rw [show x = -(z : ZMod 7927) from rfl, he.neg_pow, cast_pow_eq_neg_one hd, neg_neg]
  have hde : d ∣ e := orderOf_dvd_of_pow_eq_one hx
  have hz : (z : ZMod 7927) ≠ 0 := by
    intro hz
    have hp := cast_pow_eq_neg_one hd
    have he0 : e ≠ 0 := he.pos.ne'
    rw [hz, zero_pow he0] at hp
    exact (by decide : (0 : ZMod 7927) ≠ -1) hp
  have hx0 : x ≠ 0 := neg_ne_zero.mpr hz
  have hcard : d ∣ 3 * (2 * 1321) := by
    change orderOf x ∣ 7927 - 1
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx0)
  have hcop2 : d.Coprime 2 := (he.of_dvd_nat hde).coprime_two_right
  have hp : Nat.Prime 1321 := by decide +kernel
  have hcop1321 : d.Coprime 1321 :=
    (hp.coprime_iff_not_dvd.mpr (fun h => hl (h.trans hde))).symm
  exact ⟨hde, (hcop2.mul_right hcop1321).dvd_of_dvd_mul_right hcard⟩

private theorem residue_of_cast {z r : ℕ} (hr : r < 7927)
    (h : (z : ZMod 7927) = (r : ZMod 7927)) : z % 7927 = r := by
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hr] using congrArg ZMod.val h

theorem coprime_exponent_residue {z e : ℕ} (hd : 7927 ∣ z ^ e + 1)
    (hl : ¬ 1321 ∣ e) (hc : ¬ 3 ∣ e) : z % 7927 = 7926 := by
  obtain ⟨hde, h3⟩ := root_order hd hl
  have hd1 : orderOf (-(z : ZMod 7927)) = 1 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp h3 with h | h
    · exact h
    · exact False.elim (hc (h ▸ hde))
  have hx := pow_orderOf_eq_one (-(z : ZMod 7927))
  rw [hd1, pow_one] at hx
  apply residue_of_cast (by decide : 7926 < 7927)
  calc
    (z : ZMod 7927) = -(-(z : ZMod 7927)) := (neg_neg _).symm
    _ = -1 := congrArg Neg.neg hx
    _ = _ := by decide +kernel

theorem cubic_residues {z e : ℕ} (hd : 7927 ∣ z ^ e + 1)
    (hl : ¬ 1321 ∣ e) :
    z % 7927 = 7926 ∨ z % 7927 = 3760 ∨ z % 7927 = 4168 := by
  let x : ZMod 7927 := z
  have hx : (-x) ^ 3 = 1 := (orderOf_dvd_iff_pow_eq_one).mp (root_order hd hl).2
  have hodd : Odd (3 : ℕ) := by decide
  rw [hodd.neg_pow] at hx
  have hpoly : x ^ 3 + 1 = 0 := by linear_combination -hx
  have hsum : (3760 : ZMod 7927) + 4168 = 1 := by decide +kernel
  have hprod : (3760 : ZMod 7927) * 4168 = 1 := by decide +kernel
  have hfac : (x+1) * (x-3760) * (x-4168) = x^3+1 := by
    calc
      _ = (x+1) * (x^2-((3760:ZMod 7927)+4168)*x+(3760:ZMod 7927)*4168) := by ring
      _ = _ := by rw [hsum, hprod]; ring
  rw [hpoly, mul_eq_zero, mul_eq_zero] at hfac
  rcases hfac with (h | h) | h
  · left
    apply residue_of_cast (by decide : 7926 < 7927)
    exact (eq_neg_of_add_eq_zero_left h).trans (by decide +kernel)
  · right
    left
    exact residue_of_cast (by decide : 3760 < 7927) (sub_eq_zero.mp h)
  · right
    right
    exact residue_of_cast (by decide : 4168 < 7927) (sub_eq_zero.mp h)

#print axioms seed_excluded
#print axioms exponent_odd
#print axioms coprime_exponent_residue
#print axioms cubic_residues

end Erdos1052Source7927
