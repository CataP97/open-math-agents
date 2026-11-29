import Mathlib

/-! Lifting a parameter digit gives uniform local digits for a nonsingular monomial. -/

namespace Erdos396CyclotomicPowers

open Polynomial

theorem monomial_shift {a t u p j E : ℕ} (hj : 0<j) :
    a*(t+p^j*u)^E ≡ a*t^E+p^j*(a*E*t^(E-1)*u) [MOD p^(j+1)] := by
  let m := p^(j+1)
  have hd : m∣(p^j*u)^2 := by
    change p^(j+1)∣(p^j*u)^2
    rw [mul_pow, ← pow_mul]
    exact (pow_dvd_pow p (show j+1≤j*2 by omega)).trans (dvd_mul_right _ _)
  let y : ZMod m := ((p^j*u : ℕ) : ZMod m)
  have hy : y^2=0 := by
    change ((p^j*u : ℕ) : ZMod m)^2=0
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have h := eval_add_of_sq_eq_zero (X^E : (ZMod m)[X]) (t : ZMod m) y hy
  simp only [y, eval_pow, eval_X, derivative_X_pow, eval_mul, eval_C, Nat.cast_mul,
    Nat.cast_pow] at h
  apply (ZMod.natCast_eq_natCast_iff _ _ m).mp
  push_cast
  rw [h]
  ring

theorem monomial_next_digit {a t p j E : ℕ} (hp : p.Prime) (hj : 0<j)
    (ha : ¬p∣a) (hE : ¬p∣E) (ht : ¬p∣t) (d : Fin p) :
    ∃! u : Fin p,
      a*(t+p^j*u.val)^E ≡ a*t^E+p^j*d.val [MOD p^(j+1)] := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let K := a*E*t^(E-1)
  have hK : (K : ZMod p) ≠ 0 := by
    have not_zero (x : ℕ) (hx : ¬p∣x) : (x : ZMod p) ≠ 0 :=
      fun h => hx ((ZMod.natCast_eq_zero_iff _ _).mp h)
    dsimp only [K]
    push_cast
    exact mul_ne_zero (mul_ne_zero (not_zero a ha) (not_zero E hE))
      (pow_ne_zero _ (not_zero t ht))
  have equiv (u : Fin p) :
      a*(t+p^j*u.val)^E ≡ a*t^E+p^j*d.val [MOD p^(j+1)] ↔
        (K : ZMod p)*(u.val : ZMod p) = (d.val : ZMod p) := by
    have hShift : a*(t+p^j*u.val)^E ≡ a*t^E+p^j*(K*u.val) [MOD p^(j+1)] :=
      monomial_shift hj
    rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
    constructor
    · intro h
      have hmul := Nat.ModEq.add_left_cancel' (a*t^E) (hShift.symm.trans h)
      rw [pow_succ] at hmul
      exact Nat.ModEq.mul_left_cancel' (pow_ne_zero _ hp.ne_zero) hmul
    · intro h
      have hmul := h.mul_left' (p^j)
      rw [← pow_succ] at hmul
      exact hShift.trans (hmul.add_left (a*t^E))
  let z : ZMod p := (d.val : ZMod p) / (K : ZMod p)
  let u : Fin p := ⟨z.val, ZMod.val_lt z⟩
  have hu : (K : ZMod p)*(u.val : ZMod p) = (d.val : ZMod p) := by
    change (K : ZMod p)*(z.val : ZMod p) = (d.val : ZMod p)
    rw [ZMod.natCast_zmod_val, mul_comm]
    exact div_mul_cancel₀ _ hK
  refine ⟨u, (equiv u).mpr hu, ?_⟩
  intro v hv
  apply Fin.ext
  have hc := mul_left_cancel₀ hK (((equiv v).mp hv).trans hu.symm)
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp hc).eq_of_lt_of_lt v.isLt u.isLt

#print axioms monomial_shift
#print axioms monomial_next_digit

end Erdos396CyclotomicPowers
