import BalancePrefix

/-! A bound depending only on the fixed part of the completion. -/

namespace Erdos1052FiniteHighChain

open Finset
open private scale_succ from BalancePrefix

private theorem envelope {value exponent : ℕ → ℕ} {L : ℕ}
    (positive : ∀ j < L, 0 < exponent j)
    (advance : ∀ j < L, value (j+1)+1=2^exponent j*value j) (h0 : 1 ≤ value 0) :
    ∀ j ≤ L, 2^scale exponent j*(value 0-1)+1 ≤ value j ∧
      value j ≤ 2^scale exponent j*value 0 := by
  intro j hj
  induction j with
  | zero =>
    simp only [scale,range_zero,sum_empty,pow_zero,one_mul,le_refl,and_true]
    omega
  | succ j ih =>
    obtain ⟨hlo,hhi⟩ := ih (by omega)
    specialize advance j (by omega)
    have hpow : 2 ≤ 2^exponent j := by
      simpa only [pow_one] using
        (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (positive j (by omega)))
    rw [scale_succ,pow_add]
    have hlo' := Nat.mul_le_mul_left (2^exponent j) hlo
    have hhi' := Nat.mul_le_mul_left (2^exponent j) hhi
    have hprod : 2^exponent j*(2^scale exponent j*(value 0-1)+1) =
        2^scale exponent j*2^exponent j*(value 0-1)+2^exponent j := by ring
    have hprod' : 2^exponent j*(2^scale exponent j*value 0) =
        2^scale exponent j*2^exponent j*value 0 := by ring
    rw [hprod,←advance] at hlo'
    rw [hprod',←advance] at hhi'
    exact ⟨by omega,by omega⟩

/-- The two cleared-denominator coefficients are independent of the chain and
the binary exponent when the outside support and the odd core are fixed. -/
theorem fixed_complement_bound {value exponent : ℕ → ℕ} {L a B C : ℕ}
    (hB : 0 < B) (hC : 0 < C)
    (hprime : ∀ j ≤ L, (value j).Prime ∧ value j ≠ 2)
    (high : ∀ j < L, 5 ≤ exponent j)
    (advance : ∀ j < L, value (j+1)+1 = 2^exponent j*value j)
    (hBinary : scale exponent L ≤ a)
    (balance : B*value L*2^a = C*(value 0+1)*2^scale exponent L*(2^a+1)) :
    L < max (2*C) (C*(4*B+1)+B+B*(2*B)^B*(4*B)) := by
  have positive (j) (hj : j < L) : 0 < exponent j := (by decide : 0 < 5).trans_le (high j hj)
  by_cases hbig : 2*C ≤ 2^a
  swap
  · have hLength : L ≤ scale exponent L := calc
      _ = ∑ _ ∈ range L, 1 := by simp
      _ ≤ _ := sum_le_sum (fun j hj => positive j (mem_range.mp hj))
    have ha : a < 2^a := Nat.lt_two_pow_self
    have hshort : L < 2*C := by omega
    exact hshort.trans_le (le_max_left _ _)
  have p01 : 1 ≤ value 0 := (by decide : 1 ≤ 2).trans (hprime 0 (by omega)).1.two_le
  obtain ⟨envLow,envHigh⟩ := envelope positive advance p01 L le_rfl
  let Q : ℝ := value 0
  let X : ℝ := (2:ℝ)^a
  let Y : ℝ := (2:ℝ)^scale exponent L
  let Z : ℝ := (value L:ℝ)/Y
  have hX : 0 < X := by positivity
  have hY : 0 < Y := by positivity
  have hZeq : (B:ℝ)*Z = (C:ℝ)*(Q+1)*(1+1/X) := by
    have h : (B:ℝ)*(value L:ℝ)*X = (C:ℝ)*(Q+1)*Y*(X+1) := by
      dsimp only [X,Y,Q]
      exact_mod_cast balance
    dsimp only [Z]
    field_simp [hX.ne',hY.ne']
    linear_combination h
  have hZLow : Q-1 ≤ Z := by
    have h := (Nat.le_succ (2^scale exponent L*(value 0-1))).trans envLow
    have hR : ((2^scale exponent L*(value 0-1):ℕ):ℝ) ≤ (value L:ℝ) := by exact_mod_cast h
    push_cast [Nat.cast_sub p01] at hR
    exact (le_div_iff₀ hY).mpr (by simpa only [Q,Y,mul_comm] using hR)
  have hZHigh : Z ≤ Q := by
    have h : (value L:ℝ) ≤ Y*Q := by dsimp only [Y,Q]; exact_mod_cast envHigh
    exact (div_le_iff₀ hY).mpr (by simpa only [mul_comm] using h)
  have gap : C < B := by
    by_contra! hnot
    have hU := mul_le_mul_of_nonneg_left hZHigh (Nat.cast_nonneg B)
    rw [hZeq] at hU
    have hQC := mul_le_mul_of_nonneg_right (show (B:ℝ) ≤ C by exact_mod_cast hnot)
      (show 0 ≤ Q by positivity)
    have hOne : 1 ≤ 1+1/X := le_add_of_nonneg_right (by positivity)
    have hW := mul_le_mul_of_nonneg_left hOne (show 0 ≤ (C:ℝ)*(Q+1) by positivity)
    rw [mul_one] at hW
    have hC' : 0 < (C:ℝ) := by exact_mod_cast hC
    nlinarith only [hU,hQC,hW,hC']
  have hO : (C:ℝ)/X ≤ 1/2 := (div_le_iff₀ hX).mpr (by
    have h : 2*(C:ℝ) ≤ X := by dsimp only [X]; exact_mod_cast hbig
    linarith only [h])
  have hBnd : (B:ℝ)*(Q-1) ≤ ((C:ℝ)+1/2)*(Q+1) := calc
    _ ≤ (B:ℝ)*Z := mul_le_mul_of_nonneg_left hZLow (Nat.cast_nonneg B)
    _ = (C:ℝ)*(Q+1)*(1+1/X) := hZeq
    _ = ((C:ℝ)+C/X)*(Q+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add le_rfl hO) (by positivity)
  have hGapCast : (C:ℝ)+1 ≤ B := by exact_mod_cast (show C+1 ≤ B by omega)
  have hHalf : (1/2:ℝ) ≤ (B:ℝ)-C-1/2 := by linarith only [hGapCast]
  have hMul := mul_le_mul_of_nonneg_right hHalf (show 0 ≤ Q by positivity)
  have hQ : Q ≤ (4:ℝ)*B := by nlinarith only [hBnd,hMul,hGapCast]
  have hHead : value 0 ≤ 4*B := by dsimp only [Q] at hQ; exact_mod_cast hQ
  let pad := C*(4*B+1)
  have hPad : C*(value 0+1) ≤ B*31^pad := calc
    _ ≤ pad := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 31^pad := (Nat.lt_pow_self (by decide : 1 < (31:ℕ))).le
    _ ≤ _ := Nat.le_mul_of_pos_left _ hB
  have hl := length_from_balance (Nat.mul_pos hC (by omega)) hB hprime high advance hBinary balance hPad
  have hm := Nat.mul_le_mul_left (B*(2*B)^B) hHead
  have hShort : L < pad+B+B*(2*B)^B*(4*B) := by omega
  exact hShort.trans_le (le_max_right _ _)

private theorem odd_zero {b : ℕ} (h : Odd b) : b.factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd
    (Nat.prime_two.coprime_iff_not_dvd.mp h.coprime_two_left)

/-- For an odd complementary denominator, the same completion identity also
gives the requisite bound on the sum of the binary edge exponents. -/
theorem odd_complement_bound {value exponent : ℕ → ℕ} {L a D C : ℕ}
    (hD : Odd D) (hC : 0 < C)
    (hprime : ∀ j ≤ L, (value j).Prime ∧ value j ≠ 2)
    (high : ∀ j < L, 5 ≤ exponent j)
    (advance : ∀ j < L, value (j+1)+1 = 2^exponent j * value j)
    (balance : (2*D)*value L*2^a = C*(value 0+1)*2^scale exponent L*(2^a+1)) :
    let B := 2*D
    L < max (2*C) (C*(4*B+1)+B+B*(2*B)^B*(4*B)) := by
  intro B
  have hBottom := hprime 0 (by omega)
  have hTop := hprime L le_rfl
  have hOdd0 := hBottom.1.odd_of_ne_two hBottom.2
  have hOddL := hTop.1.odd_of_ne_two hTop.2
  have hC0 : C*(value 0+1) ≠ 0 := mul_ne_zero hC.ne' (Nat.succ_ne_zero _)
  have hdivA : 2 ∣ C*(value 0+1) := (even_iff_two_dvd.mp hOdd0.add_one).mul_left C
  have hAval := Nat.prime_two.factorization_pos_of_dvd hC0 hdivA
  have hv (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) :
      (x*y).factorization 2 = x.factorization 2+y.factorization 2 := by
    rw [Nat.factorization_mul hx hy,Finsupp.add_apply]
  have hB0 : 2*D ≠ 0 := mul_ne_zero (by decide) hD.pos.ne'
  have hBval : (2*D).factorization 2 = 1 := by
    rw [hv _ _ (by decide) hD.pos.ne',Nat.prime_two.factorization_self,odd_zero hD,add_zero]
  have pow0 (j : ℕ) : (2:ℕ)^j ≠ 0 := (Nat.two_pow_pos _).ne'
  have hZ := congrArg (fun n : ℕ => n.factorization 2) balance
  change ((2*D)*value L*2^a).factorization 2 =
    (C*(value 0+1)*2^scale exponent L*(2^a+1)).factorization 2 at hZ
  rw [hv _ _ (mul_ne_zero hB0 hOddL.pos.ne') (pow0 a),
    hv _ _ hB0 hOddL.pos.ne',hBval,odd_zero hOddL,add_zero,
    Nat.factorization_pow_self Nat.prime_two,
    hv _ _ (mul_ne_zero hC0 (pow0 _)) (Nat.succ_ne_zero _),
    hv _ _ hC0 (pow0 _),Nat.factorization_pow_self Nat.prime_two] at hZ
  have hBinary : scale exponent L ≤ a := by omega
  exact fixed_complement_bound (Nat.mul_pos (by decide) hD.pos) hC hprime high advance hBinary balance

#print axioms fixed_complement_bound
#print axioms odd_complement_bound

end Erdos1052FiniteHighChain
