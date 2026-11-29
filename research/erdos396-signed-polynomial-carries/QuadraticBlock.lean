import SignedCarry

/-! In a separated quadratic block, the sign of the linear term controls every carry. -/

namespace Erdos396SignedCarry
open Finset

theorem quadratic_valuation {p n i s d : ℕ} {c : ℤ} (pr : p.Prime)
    (spos : 0 < s) (small : 2*(i+c.natAbs+d) < p)
    (repr : (n:ℤ)=i+c*(p:ℤ)^s+d*(p:ℤ)^(2*s)) :
    n.centralBinom.factorization p=if c < 0 then s else 0 := by
  let t : ℤ := (p:ℤ)^s
  have one : (1:ℤ) ≤ p := by exact_mod_cast pr.one_lt.le
  have two : (2:ℤ) ≤ p := by exact_mod_cast pr.two_le
  have tp : (p:ℤ) ≤ t := by
    change (p:ℤ) ≤ (p:ℤ)^s
    simpa using pow_le_pow_right₀ one (show 1 ≤ s by omega)
  have tpos : 0 < t := by omega
  have t1 : 1 ≤ t := by omega
  have cAbs : -(c.natAbs:ℤ) ≤ c ∧ c ≤ c.natAbs := by cases c <;> simp <;> omega
  have i0 : (0:ℤ) ≤ i := by positivity
  have d0 : (0:ℤ) ≤ d := by positivity
  have abs0 : (0:ℤ) ≤ c.natAbs := by positivity
  have smallI : 2*((i:ℤ)+c.natAbs+d) < p := by exact_mod_cast small
  have pow2 : (p:ℤ)^(2*s)=t^2 := by rw [two_mul,pow_add,pow_two]
  have shape : (n:ℤ)=i+c*t+d*t^2 := by simpa only [t,pow2] using repr
  have square : t ≤ t^2 := by
    simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left t1 tpos.le
  have i2 := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ t^2 by omega) i0
  rw [mul_one] at i2
  have cLower := mul_le_mul_of_nonneg_right cAbs.1 tpos.le
  have cUpper := mul_le_mul_of_nonneg_right cAbs.2 tpos.le
  have cm := mul_le_mul_of_nonneg_left square abs0
  have ceiling := mul_lt_mul_of_pos_right smallI (show (0:ℤ) < t^2 by positivity)
  have upper : n+n < p^(2*s+1) := by
    have hi : (n:ℤ)+n < (p:ℤ)^(2*s+1) := by
      rw [pow_succ,pow2]
      nlinarith
    exact_mod_cast hi
  let r : ℕ→ℤ := fun j => if j ≤ s then i else i+c*t
  have fits : ∀ j ∈ Ico 1 (2*s+1), -((p^j:ℕ):ℤ) < 2*r j ∧ 2*r j < ((p^j:ℕ):ℤ) ∧
        ∃ q : ℤ,(n:ℤ)=r j+((p^j:ℕ):ℤ)*q := by
    intro j hj
    obtain ⟨j1,j2⟩ := Finset.mem_Ico.mp hj
    push_cast
    by_cases early : j ≤ s
    · have pj : (p:ℤ) ≤ (p:ℤ)^j := by simpa using pow_le_pow_right₀ one j1
      have below : 2*(i:ℤ) < (p:ℤ)^j := by linarith
      obtain ⟨m,hm⟩ := pow_dvd_pow p early
      have tm : t=(p:ℤ)^j*m := by dsimp [t]; exact_mod_cast hm
      simp only [r,if_pos early]
      refine ⟨by omega,below,(c*(m:ℤ)+d*(m:ℤ)*t),?_⟩
      rw [shape,tm]
      ring
    · have late : s+1 ≤ j := by omega
      have compare : (p:ℤ)^s*(p:ℤ) ≤ (p:ℤ)^j := by
        rw [←pow_succ]
        exact pow_le_pow_right₀ one late
      have base : t*(p:ℤ) ≤ (p:ℤ)^j := compare
      have budget := mul_lt_mul_of_pos_right smallI tpos
      have iT := mul_le_mul_of_nonneg_left t1 i0
      rw [mul_one] at iT
      obtain ⟨m,hm⟩ := pow_dvd_pow p (show j ≤ 2*s by omega)
      have upperEq : (p:ℤ)^(2*s)=(p:ℤ)^j*m := by exact_mod_cast hm
      simp only [r,if_neg early]
      refine ⟨by nlinarith,by nlinarith,(d:ℤ)*m,?_⟩
      rw [repr,upperEq]
      change ↑i + c*t + ↑d*((p:ℤ)^j*↑m) = _
      ring
  have sign : (i:ℤ)+c*t < 0 ↔ c < 0 := by
    constructor
    · intro low
      by_contra! cn
      have := mul_nonneg cn tpos.le
      omega
    · intro neg
      have cn : c ≤ -1 := by omega
      have cmul := mul_le_mul_of_nonneg_right cn tpos.le
      linarith
  rw [valuation_eq_negative_cuts pr upper r fits]
  by_cases neg : c < 0
  · have filtered : ((Ico 1 (2*s+1)).filter fun j => r j < 0) = Ico (s+1) (2*s+1) := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_Ico]
      by_cases early : j ≤ s
      · simp [r,early]
        omega
      · simp only [r,if_neg early,sign,neg,and_true]
        omega
    rw [filtered,Nat.card_Ico,if_pos neg]
    omega
  · have empty : ((Ico 1 (2*s+1)).filter fun j => r j < 0)=∅ := by
      ext j
      by_cases early : j ≤ s <;> simp [r,early,sign,neg]
    simp [empty,neg]

end Erdos396SignedCarry

#print axioms Erdos396SignedCarry.quadratic_valuation
