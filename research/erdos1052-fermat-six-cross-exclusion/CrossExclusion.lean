import FermatSixOrders

/-! Directed mutual-supply and seed-divisor exclusions. -/

namespace Erdos1052FermatSix

private theorem cast_divides_succ {n b e : ℕ} : n ∣ b^e+1 ↔ (b : ZMod n)^e = -1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one, add_eq_zero_iff_eq_neg]

private theorem odd_multiple_of_neg_power {n b d e : ℕ}
    (hd : 0 < d) (horder : orderOf (b : ZMod n) = 2*d)
    (hneg : (b : ZMod n)^d = -1) (he : n ∣ b^e+1) :
    ∃ k : ℕ, Odd k ∧ e = d*k := by
  have hone : (b : ZMod n)^(e+d) = 1 := by
    rw [pow_add,cast_divides_succ.mp he,hneg,neg_mul_neg,one_mul]
  have hdiv := orderOf_dvd_of_pow_eq_one hone
  rw [horder] at hdiv
  obtain ⟨j,hj⟩ := hdiv
  have hpos : 0 < j := by by_contra! h; simp [show j=0 by omega] at hj; omega
  refine ⟨2*j-1,?_ ,?_⟩
  · exact Nat.odd_iff.mpr (by omega)
  · have hsum : d*(2*j-1)+d = d*(2*j) := by
      have hprod : (2*j-1).succ = 2*j := by omega
      rw [←Nat.mul_succ,hprod]
    have expr : 2*d*j = d*(2*j) := by ring
    omega

/-- If one power has an odd component divisor, every odd multiple of the
exponent keeps this divisor. -/
theorem shift_odd_multiple {n b d k : ℕ} (hk : Odd k) (hdiv : n ∣ b^d+1) :
    n ∣ b^(d*k)+1 := by
  apply hdiv.trans
  rw [pow_mul]
  simpa only [one_pow] using hk.nat_add_dvd_pow_add_pow (b^d) 1

theorem Q_in_P_successor_forces_14081 {e : ℕ} (h : Q ∣ P^e+1) : 14081 ∣ P^e+1 := by
  obtain ⟨k,hk,rfl⟩ := odd_multiple_of_neg_power (d:=33640210655360)
    (by decide) order_P_mod_Q P_half_neg h
  rw [show (33640210655360:ℕ)=640*52562829149 by decide,mul_assoc]
  exact shift_odd_multiple ((by decide : Odd (52562829149:ℕ)).mul hk)
    (cast_divides_succ.mpr P_forbidden_half)

theorem P_in_Q_successor_forces_10753 {e : ℕ} (h : P ∣ Q^e+1) : 10753 ∣ Q^e+1 := by
  obtain ⟨k,hk,rfl⟩ := odd_multiple_of_neg_power (d:=137088)
    (by decide) order_Q_mod_P Q_half_neg h
  rw [show (137088:ℕ)=896*153 by decide,mul_assoc]
  exact shift_odd_multiple ((by decide : Odd (153:ℕ)).mul hk)
    (cast_divides_succ.mpr Q_forbidden_half)

/-- Turn a checked modular power whose successor is the modulus into divisibility. -/
theorem divisor_from_modular_certificate {n b e bits : ℕ}
    (hfit : e < 2^bits) (hmod : Erdos1052Pocklington.modularPow n b bits e+1=n) :
    n ∣ b^e+1 := by
  have zp := Erdos1052Pocklington.pow_eq_of_modularPow
    (n:=n) (a:=b) (exponent:=e) (bits:=bits) hfit rfl
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  calc
    ((b^e+1 : ℕ) : ZMod n) = ((Erdos1052Pocklington.modularPow n b bits e+1 : ℕ) : ZMod n) := by
      push_cast
      rw [zp]
    _ = 0 := by rw [hmod,ZMod.natCast_self]

private theorem seed_modular_certificate {b d : ℕ}
    (hm : Erdos1052Pocklington.modularPow b 2 12 (64*d)+1=b) (hd : 64*d < 2^12) :
    b ∣ 2^(64*d)+1 := divisor_from_modular_certificate hd hm

/-- Seed small-prime witnesses on the exact six-adic branch. -/
theorem seed_forbidden_product {m : ℕ} (hm : Odd m) :
    (3 ∣ m → 769 ∣ 2^(64*m)+1) ∧
    (13 ∣ m → 3329 ∣ 2^(64*m)+1) ∧
    (31 ∣ m → 7937 ∣ 2^(64*m)+1) ∧
    (23 ∣ m → 11777 ∣ 2^(64*m)+1) ∧
    (55 ∣ m → 14081 ∣ 2^(64*m)+1) := by
  have shift {d r : ℕ} (hd : d ∣ m) (hr : r ∣ 2^(64*d)+1) : r ∣ 2^(64*m)+1 := by
    obtain ⟨k,hk⟩ := hd
    have hMul : Odd (d*k) := hk ▸ hm
    have hko : Odd k := Nat.Odd.of_mul_right hMul
    rw [hk,←mul_assoc]
    exact shift_odd_multiple hko hr
  exact ⟨fun h => shift h (seed_modular_certificate (by decide +kernel) (by decide +kernel)),
    fun h => shift h (seed_modular_certificate (by decide +kernel) (by decide +kernel)),
    fun h => shift h (seed_modular_certificate (by decide +kernel) (by decide +kernel)),
    fun h => shift h (seed_modular_certificate (by decide +kernel) (by decide +kernel)),
    fun h => shift h (seed_modular_certificate (by decide +kernel) (by decide +kernel))⟩

#print axioms Q_in_P_successor_forces_14081
#print axioms P_in_Q_successor_forces_10753
#print axioms seed_forbidden_product

end Erdos1052FermatSix
