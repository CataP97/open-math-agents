import Mathlib

/-! Exact binary order for all prime divisors of a dyadic sum of powers. -/

namespace Erdos1052NonFermat

private theorem two_ne_zero {p : ℕ} (hp : p.Prime) (hp2 : p≠2) : (2:ZMod p) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)

/-- The full two-part belongs to the order. The odd part divides the multiplier. -/
theorem binary_seed_order {s m p : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (hseed : p ∣ 2^(2^s*m)+1) :
    ∃ d, d ∣ m ∧ orderOf (2:ZMod p)=2^(s+1)*d ∧ 2^(s+1)*d ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (2<p) := ⟨lt_of_le_of_ne hp.two_le (Ne.symm hp2)⟩
  have hn := (ZMod.natCast_eq_zero_iff (2^(2^s*m)+1) p).mpr hseed
  push_cast at hn
  have minus : (2:ZMod p)^(2^s*m) = -1 := eq_neg_of_add_eq_zero_left hn
  have double : (2:ZMod p)^(2^(s+1)*m) = 1 := by
    rw [show 2^(s+1)*m = (2^s*m)*2 by rw [pow_succ]; ring, pow_mul, minus]
    simp
  have divis := orderOf_dvd_iff_pow_eq_one.mpr double
  have notDivis : ¬ orderOf (2:ZMod p) ∣ 2^s*m := by
    intro had
    exact ZMod.neg_one_ne_one (minus.symm.trans (orderOf_dvd_iff_pow_eq_one.mp had))
  obtain ⟨u,d,hu,hd,eq⟩ := Nat.dvd_mul.mp divis
  obtain ⟨t,ht,hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
  have not_le : ¬ t ≤ s := by
    intro h
    apply notDivis
    rw [←eq,hu]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 h) hd
  have exactT : t=s+1 := by omega
  have order : orderOf (2:ZMod p) = 2^(s+1)*d := by rw [←eq,hu,exactT]
  have pdiv := orderOf_dvd_iff_pow_eq_one.mpr
    (ZMod.pow_card_sub_one_eq_one (two_ne_zero hp hp2))
  exact ⟨d,hd,order,order ▸ pdiv⟩

/-- A square root of 2 divides the available multiplicative order by two. -/
theorem extra_two_of_square {p D : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (order : orderOf (2:ZMod p) = D)
    (square : IsSquare (2:ZMod p)) : 2*D ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, eq⟩ := square
  have rn : r≠0 := by
    intro e
    exact two_ne_zero hp hp2 (by rw [eq,e,mul_zero])
  have odds := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have parity : 2*((p-1)/2)=p-1 := by omega
  have pw : (2:ZMod p)^((p-1)/2)=1 := by
    rw [show (2:ZMod p)=r^2 by simpa only [pow_two] using eq, ←pow_mul, parity]
    exact ZMod.pow_card_sub_one_eq_one rn
  have dv : D ∣ (p-1)/2 := order ▸ orderOf_dvd_iff_pow_eq_one.mpr pw
  rw [←parity]
  exact Nat.mul_dvd_mul_left _ dv

theorem advanced_seed_order {s m p : ℕ} (hs : 2 ≤ s) (hp : p.Prime) (hp2 : p≠2)
    (hseed : p ∣ 2^(2^s*m)+1) :
    ∃ d, d ∣ m ∧ orderOf (2:ZMod p)=2^(s+1)*d ∧ 2^(s+2)*d ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨d, hd, order, divs⟩ := binary_seed_order hp hp2 hseed
  have small : 8 ∣ p-1 := by
    apply dvd_trans _ divs
    exact (Nat.pow_dvd_pow 2 (show 3 ≤ s+1 by omega)).trans (dvd_mul_right _ _)
  have pm : p%8=1 := by
    have hm := Nat.dvd_iff_mod_eq_zero.mp small
    have pp := hp.two_le
    omega
  have sq : IsSquare (2:ZMod p) := FiniteField.isSquare_two_iff.mpr (by
    rw [ZMod.card p,pm]; decide)
  refine ⟨d,hd,order,?_⟩
  rw [show 2^(s+2)*d=2*(2^(s+1)*d) by rw [show s+2=(s+1)+1 by omega,pow_succ]; ring]
  exact extra_two_of_square hp hp2 order sq

end Erdos1052NonFermat

#print axioms Erdos1052NonFermat.binary_seed_order
#print axioms Erdos1052NonFermat.extra_two_of_square
#print axioms Erdos1052NonFermat.advanced_seed_order
