import FiniteState

/-! A terminal balance puts most of a finite high chain in the rational state interval. -/

namespace Erdos1052FiniteHighChain

open Finset

def scale (exponent : ℕ → ℕ) (n : ℕ) := ∑ j ∈ range n, exponent j

private theorem scale_succ (exponent : ℕ → ℕ) (n : ℕ) :
    scale exponent (n+1) = scale exponent n + exponent n :=
  sum_range_succ _ _

private theorem prefix_states {exponent : ℕ → ℕ} {state : ℕ → ℤ} {L B A padding : ℕ}
    (hB : 0 < B) (high : ∀ j < L, 5 ≤ exponent j)
    (step : ∀ j < L, state (j+1)+B = (2:ℤ)^exponent j * state j)
    (terminal : 0 < state L ∧ state L ≤ (A:ℤ))
    (hPadding : A ≤ B*31^padding) {j : ℕ} (hRoom : j+padding ≤ L) :
    0 < state j ∧ state j ≤ (B:ℤ) := by
  have last_index : j+(L-j) = L := by omega
  have hpos : 0 < state j := by
    by_contra! hneg
    have forward (n : ℕ) (hn : j+n ≤ L) : state (j+n) ≤ 0 := by
      induction n with
      | zero => simpa only [add_zero] using hneg
      | succ n ih =>
        have hz := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (2:ℤ)^exponent (j+n))
          (ih (by omega))
        rw [←step (j+n) (by omega)] at hz
        simpa only [Nat.add_assoc] using (show state (j+n+1) ≤ 0 by omega)
    have h := forward (L-j) (by omega)
    rw [last_index] at h
    exact (not_lt_of_ge h) terminal.1
  refine ⟨hpos,?_⟩
  by_contra! hlarge
  have growth (n : ℕ) (hn : j+n ≤ L) :
      (31:ℤ)^n * state j ≤ state (j+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hprev := ih (by omega)
      have hp1 : (1:ℤ) ≤ 31^n := one_le_pow₀ (by norm_num)
      have hprev0 : state j ≤ state (j+n) := by
        simpa only [one_mul] using (mul_le_mul_of_nonneg_right hp1 hpos.le).trans hprev
      have hprevB : (B:ℤ) < state (j+n) := hlarge.trans_le hprev0
      have h2 : (32:ℤ) ≤ (2:ℤ)^exponent (j+n) := by
        simpa only [show (2:ℤ)^5 = 32 by decide] using
          (pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) (high (j+n) (by omega)))
      have hmul := mul_le_mul_of_nonneg_right h2
        ((show (0:ℤ) ≤ B by positivity).trans hprevB.le)
      have hstep := step (j+n) (by omega)
      have hl : 31*state (j+n) ≤ state (j+n+1) := by nlinarith only [hprevB,hmul,hstep]
      calc
        _ = 31*((31:ℤ)^n * state j) := by rw [pow_succ]; ring
        _ ≤ 31*state (j+n) := mul_le_mul_of_nonneg_left hprev (by norm_num)
        _ ≤ _ := by simpa only [Nat.add_assoc] using hl
  have hlast := growth (L-j) (by omega)
  rw [last_index] at hlast
  have hPow : (31:ℤ)^padding ≤ (31:ℤ)^(L-j) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hCast : (A:ℤ) ≤ (B:ℤ)*(31:ℤ)^padding := by exact_mod_cast hPadding
  have hstrict : (B:ℤ)*(31:ℤ)^padding < (31:ℤ)^(L-j) * state j := calc
    _ ≤ (B:ℤ)*(31:ℤ)^(L-j) := mul_le_mul_of_nonneg_left hPow (by positivity)
    _ = (31:ℤ)^(L-j)*(B:ℤ) := mul_comm _ _
    _ < _ := mul_lt_mul_of_pos_left hlarge (by positivity)
  exact (not_lt_of_ge (terminal.2.trans hCast)) (hstrict.trans_le hlast)

set_option maxHeartbeats 1000000 in
/-- An explicit length bound from the exact cleared-denominator balance. -/
theorem length_from_balance {value exponent : ℕ → ℕ} {L a A B padding : ℕ}
    (hA : 0 < A) (hB : 0 < B)
    (hprime : ∀ j ≤ L, (value j).Prime ∧ value j ≠ 2)
    (high : ∀ j < L, 5 ≤ exponent j)
    (advance : ∀ j < L, value (j+1)+1 = 2^exponent j * value j)
    (hBinary : scale exponent L ≤ a)
    (balance : B*value L*2^a = A*2^scale exponent L*(2^a+1))
    (hPadding : A ≤ B*31^padding) :
    L < padding+B+B*(2*B)^B*value 0 := by
  let state (j : ℕ) := (B:ℤ)*(value j:ℤ)-(A:ℤ)*(2:ℤ)^scale exponent j
  have hstep (j) (hj : j < L) :
      state (j+1)+B = (2:ℤ)^exponent j * state j := by
    have hs : (value (j+1):ℤ)+1 = (2:ℤ)^exponent j*(value j:ℤ) := by
      exact_mod_cast advance j hj
    dsimp only [state]
    rw [scale_succ,pow_add]
    linear_combination (B:ℤ)*hs
  have hz : (B:ℤ)*(value L:ℤ)*(2:ℤ)^a =
      (A:ℤ)*(2:ℤ)^scale exponent L*((2:ℤ)^a+1) := by exact_mod_cast balance
  have hp : state L*(2:ℤ)^a=(A:ℤ)*(2:ℤ)^scale exponent L := by
    dsimp only [state]
    linear_combination hz
  have factor : (2:ℤ)^a = (2:ℤ)^scale exponent L*(2:ℤ)^(a-scale exponent L) := by
    rw [←pow_add,Nat.add_sub_of_le hBinary]
  rw [factor] at hp
  have hfactor : state L*(2:ℤ)^(a-scale exponent L)*(2:ℤ)^scale exponent L =
      (A:ℤ)*(2:ℤ)^scale exponent L := by
    convert hp using 1
    ring
  have ht := mul_right_cancel₀ (by positivity : (2:ℤ)^scale exponent L ≠ 0) hfactor
  have hterm : 0 < state L ∧ state L ≤ (A:ℤ) := by
    have hpos : 0 < state L := by
      by_contra! hn
      have hc := mul_nonpos_of_nonpos_of_nonneg hn (by positivity : 0 ≤ (2:ℤ)^(a-scale exponent L))
      rw [ht] at hc
      omega
    have hp1 : (1:ℤ) ≤ 2^(a-scale exponent L) := one_le_pow₀ (by norm_num)
    have hle := mul_le_mul_of_nonneg_left hp1 hpos.le
    exact ⟨hpos,by simpa only [mul_one,ht] using hle⟩
  by_cases hh : L < padding
  · omega
  let l := L-padding
  have hl : l ≤ L := Nat.sub_le _ _
  have hBounds (j) (hj : j ≤ l) : 0 < state j ∧ state j ≤ (B:ℤ) :=
    prefix_states hB high hstep hterm hPadding (j:=j) (by omega)
  have hlength := bounded_state_length (L:=l) hB
    (fun j hj => hprime j (hj.trans hl))
    (fun j hj => (by decide : 0 < 5).trans_le (high j (hj.trans_le hl)))
    (fun j hj => advance j (hj.trans_le hl)) hBounds
    (fun j hj => hstep j (hj.trans_le hl))
  omega

#print axioms length_from_balance

end Erdos1052FiniteHighChain
