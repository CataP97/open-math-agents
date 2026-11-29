import AffineChain

/-! Abundancy bounds for a support consisting of one constant-jump chain. -/

namespace Erdos1052ChainResidues

open Finset Function

private theorem iterate_ge_three {a x : ℚ} (ha : 2 ≤ a) (hx : 3 ≤ x) (j : ℕ) :
    3 ≤ (jump a)^[j] x := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have h : 2*3 ≤ a*((jump a)^[j] x) :=
      mul_le_mul ha ih (by norm_num) (by linarith)
    rw [iterate_succ_apply']
    dsimp [jump]
    linarith

/-- The factors above the bottom term cancel along the chain. -/
theorem chain_product_telescopes {a x : ℚ} (ha : 2 ≤ a) (hx : 3 ≤ x) (L : ℕ) :
    (∏ j ∈ range (L+1), (((jump a)^[j] x)+1)/((jump a)^[j] x)) =
      a^L*(x+1)/((jump a)^[L] x) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [prod_range_succ,ih]
    have hNext : (jump a)^[L+1] x+1=a*((jump a)^[L] x) := by
      rw [iterate_succ_apply']
      simp [jump]
    have hL : 0 < (jump a)^[L] x := lt_of_lt_of_le (by norm_num) (iterate_ge_three ha hx L)
    have hNextPos : 0 < (jump a)^[L+1] x :=
      lt_of_lt_of_le (by norm_num) (iterate_ge_three ha hx (L+1))
    rw [hNext,pow_succ]
    field_simp [hL.ne',hNextPos.ne']

set_option maxHeartbeats 1000000 in
theorem chain_product_bounds {a x : ℚ} (ha : 2 ≤ a) (hx : 3 ≤ x) (L : ℕ) :
    let g := ∏ j ∈ range (L+1), (((jump a)^[j] x)+1)/((jump a)^[j] x)
    (x+1)/x ≤ g ∧ g ≤ (x+1)/(x-1/(a-1)) := by
  dsimp only
  rw [chain_product_telescopes ha hx]
  let b := 1/(a-1)
  have ha1 : 0 < a-1 := by linarith
  have hx1 : 0 < x := by linarith
  have hb : 0 < b := div_pos (by norm_num) ha1
  have hbOne : b ≤ 1 := (div_le_iff₀ ha1).mpr (by linarith)
  have hLowPos : 0 < x-b := by linarith
  have hPow : 0 < a^L := pow_pos (by linarith) _
  have hPowOne : 1 ≤ a^L := one_le_pow₀ (by linarith)
  have hForm : (jump a)^[L] x = a^L*(x-b)+b := by
    rw [iterate_about_fixed_point (show a ≠ 1 by linarith)]
    simp [b,one_div]
  have hAtLeast : a^L*(x-b) ≤ (jump a)^[L] x := by rw [hForm]; linarith
  have hAtMost : (jump a)^[L] x ≤ a^L*x := by
    rw [hForm]
    have hLe : b ≤ a^L*b := by
      simpa using mul_le_mul_of_nonneg_right hPowOne hb.le
    calc
      _ ≤ a^L*(x-b)+a^L*b := add_le_add le_rfl hLe
      _ = _ := by ring
  have hPos : 0 < (jump a)^[L] x := lt_of_lt_of_le (by norm_num) (iterate_ge_three ha hx L)
  have hNum : 0 ≤ a^L*(x+1) := mul_nonneg hPow.le (by linarith)
  constructor
  · calc
      _ = (a^L*(x+1))/(a^L*x) := by field_simp [hPow.ne',hx1.ne']
      _ ≤ _ := div_le_div_of_nonneg_left hNum hPos hAtMost
  · calc
      _ ≤ (a^L*(x+1))/(a^L*(x-b)) :=
        div_le_div_of_nonneg_left hNum (mul_pos hPow hLowPos) hAtLeast
      _ = _ := by
        change (a^L*(x+1))/(a^L*(x-b)) = (x+1)/(x-b)
        field_simp [hPow.ne',hLowPos.ne']

private theorem chain_envelope {a x : ℚ} (ha : 2 ≤ a) (hx : 3 ≤ x) :
    (x+1)/(x-1/(a-1)) ≤ 1+2/(x-1) ∧
    (x+1)/(x-1/(a-1))-(x+1)/x ≤ 1/(a-1) := by
  have ha1 : 0 < a-1 := by linarith
  have hx1 : 0 < x-1 := by linarith
  have hx0 : 0 < x := by linarith
  let z := x-1/(a-1)
  have hInv : 1/(a-1) ≤ 1 := (div_le_iff₀ ha1).mpr (by linarith)
  have hZLow : x-1 ≤ z := by dsimp [z]; linarith
  have hZ : 0 < z := hx1.trans_le hZLow
  constructor
  · calc
      (x+1)/z ≤ (x+1)/(x-1) := div_le_div_of_nonneg_left (by linarith) hx1 hZLow
      _ = _ := by field_simp [hx1.ne']; ring
  · change (x+1)/z-(x+1)/x ≤ 1/(a-1)
    have hEq : (x+1)/z-(x+1)/x = (x+1)/((a-1)*(x*z)) := by
      have hDiff : (x+1)/z-(x+1)/x = (x+1)*(x-z)/(x*z) := by
        field_simp [hx0.ne',hZ.ne']
      rw [hDiff,show x-z=1/(a-1) by dsimp [z]; ring]
      field_simp [ha1.ne',hx0.ne',hZ.ne']
    rw [hEq]
    apply (div_le_div_iff₀ (mul_pos ha1 (mul_pos hx0 hZ)) ha1).mpr
    have hXNum : x+1 ≤ x*z := by
      have hBase : x+1 ≤ x*(x-1) := by
        have hz := mul_nonneg (show 0 ≤ x-3 by linarith) (show 0 ≤ x+1 by linarith)
        nlinarith
      exact hBase.trans (mul_le_mul_of_nonneg_left hZLow hx0.le)
    calc
      _ ≤ (x*z)*(a-1) := mul_le_mul_of_nonneg_right hXNum ha1.le
      _ = _ := by ring

abbrev balanceGain (c U X : ℕ) : ℚ :=
  ((2*(c:ℚ))/U)*((X:ℚ)/(X+1))

/-- A fixed core gives an explicit bound on the multiplier once the
binary seed is large and the entire simple support is one chain. -/
theorem one_chain_multiplier_bound {c U X q A : ℕ} (hc : 0 < c) (hU : 0 < U)
    (hq : 3 ≤ q) (hA : 2 ≤ A) (hX : 4*c*(4*U+1) ≤ X)
    (hLo : ((q:ℚ)+1)/q ≤ balanceGain c U X)
    (hHi : balanceGain c U X ≤ ((q:ℚ)+1)/((q:ℚ)-1/((A:ℚ)-1))) :
    A ≤ 2*U*(4*U+1)+1 := by
  let u : ℚ := U
  let d : ℚ := c
  let r : ℚ := q
  let a : ℚ := A
  let x : ℚ := X
  let b : ℚ := 4*u+1
  let H : ℚ := (2*d)/u
  let G : ℚ := H*(x/(x+1))
  have hu : 0 < u := by change (0:ℚ) < (U:ℚ); exact_mod_cast hU
  have hd : 0 < d := by change (0:ℚ) < (c:ℚ); exact_mod_cast hc
  have hr : 3 ≤ r := by change (3:ℚ) ≤ (q:ℚ); exact_mod_cast hq
  have ha : 2 ≤ a := by change (2:ℚ) ≤ (A:ℚ); exact_mod_cast hA
  have hx : 0 ≤ x := by positivity
  have hxBig : 4*d*b ≤ x := by
    change 4*(c:ℚ)*(4*(U:ℚ)+1) ≤ (X:ℚ)
    exact_mod_cast hX
  have hx1 : 0 < x+1 := by linarith
  have hr1 : 0 < r-1 := by linarith
  have hr0 : 0 < r := by linarith
  have ha1 : 0 < a-1 := by linarith
  have hb : 0 < b := by dsimp [b]; positivity
  have hbOne : 1 ≤ b := by dsimp [b]; linarith
  change (r+1)/r ≤ G at hLo
  change G ≤ (r+1)/(r-1/(a-1)) at hHi
  have hH : 0 < H := div_pos (by positivity) hu
  have hGH : G < H := by
    have hFrac : x/(x+1) < 1 := (div_lt_iff₀ hx1).mpr (by linarith)
    simpa [G] using mul_lt_mul_of_pos_left hFrac hH
  have hBase : 1 < (r+1)/r := (lt_div_iff₀ hr0).mpr (by linarith)
  have hHOne : 1 < H := hBase.trans_le (hLo.trans hGH.le)
  have hUnat : U+1 ≤ 2*c := by
    have hRat : u < 2*d := by
      simpa [H] using (lt_div_iff₀ hu).mp hHOne
    have hNat : U < 2*c := by
      change (U:ℚ) < 2*(c:ℚ) at hRat
      exact_mod_cast hRat
    omega
  have hUC : u+1 ≤ 2*d := by
    change (U:ℚ)+1 ≤ 2*(c:ℚ)
    exact_mod_cast hUnat
  have hGap : 1+1/u ≤ H := by
    change 1+1/u ≤ 2*d/u
    calc
      _ = (u+1)/u := by field_simp [hu.ne']
      _ ≤ _ := div_le_div_of_nonneg_right hUC hu.le
  have hErr : H-G=H/(x+1) := by dsimp [G]; field_simp [hx1.ne']; ring
  have hD1 : 0 < 2*u := by positivity
  have hDB : 0 < 2*u*b := by positivity
  have hErrB : H-G ≤ 1/(2*u*b) := by
    rw [hErr]
    apply (div_le_div_iff₀ hx1 hDB).mpr
    calc
      _ = 4*d*b := by dsimp [H]; field_simp [hu.ne']; ring
      _ ≤ _ := by linarith
  have hErrU : H-G ≤ 1/(2*u) := hErrB.trans
    (div_le_div_of_nonneg_left (by norm_num) hD1 (by
      simpa using mul_le_mul_of_nonneg_left hbOne hD1.le))
  have hDoubleU : 1/u = 1/(2*u)+1/(2*u) := by
    field_simp [hu.ne']
    ring
  have hGLow : 1+1/(2*u) ≤ G := by linarith
  obtain ⟨hEnv,hNear⟩ := chain_envelope ha hr
  have hMiddle : 1/(2*u) ≤ 2/(r-1) := by linarith [hHi.trans hEnv]
  have hCross := (div_le_div_iff₀ hD1 hr1).mp hMiddle
  have hSmall : r ≤ b := by change r ≤ 4*u+1; linarith
  have hNum : (r+1)*u < (2*d)*r :=
    (div_lt_div_iff₀ hr0 hu).mp (hLo.trans_lt hGH)
  have hNumNat : (q+1)*U+1 ≤ 2*c*q := by
    have hNat : (q+1)*U < 2*c*q := by
      change ((q:ℚ)+1)*(U:ℚ) < 2*(c:ℚ)*(q:ℚ) at hNum
      exact_mod_cast hNum
    omega
  have hNumGap : (r+1)*u+1 ≤ 2*d*r := by
    change ((q:ℚ)+1)*(U:ℚ)+1 ≤ 2*(c:ℚ)*(q:ℚ)
    exact_mod_cast hNumNat
  have hLarger : 1/(u*r) ≤ H-(r+1)/r := by
    apply (div_le_iff₀ (mul_pos hu hr0)).mpr
    have hCalc : (H-(r+1)/r)*(u*r) = 2*d*r-(r+1)*u := by
      dsimp [H]
      field_simp [hu.ne',hr0.ne']
    rw [hCalc]
    linarith
  have hLargerB : 1/(u*b) ≤ H-(r+1)/r :=
    (div_le_div_of_nonneg_left (by norm_num) (mul_pos hu hr0)
      (mul_le_mul_of_nonneg_left hSmall hu.le)).trans hLarger
  have hDoubleB : 1/(u*b) = 1/(2*u*b)+1/(2*u*b) := by
    field_simp [hu.ne',hb.ne']
    ring
  have hBetween : 1/(2*u*b) ≤ 1/(a-1) := by
    have hUpper : G-(r+1)/r ≤ 1/(a-1) := by linarith
    linarith
  have hCrossA := (div_le_div_iff₀ hDB ha1).mp hBetween
  have hOut : a ≤ 2*u*b+1 := by linarith
  change (A:ℚ) ≤ 2*(U:ℚ)*(4*(U:ℚ)+1)+1 at hOut
  exact_mod_cast hOut

theorem jump_bound_from_one_chain {c U X q A : ℕ} (hc : 0 < c) (hU : 0 < U)
    (hq : 3 ≤ q) (hA : 2 ≤ A) (hX : 4*c*(4*U+1) ≤ X) (L : ℕ)
    (hBalance :
      (∏ j ∈ range (L+1), (((jump (A:ℚ))^[j] (q:ℚ))+1)/((jump (A:ℚ))^[j] (q:ℚ))) =
        balanceGain c U X) :
    A ≤ 2*U*(4*U+1)+1 := by
  have hBounds := chain_product_bounds (show (2:ℚ) ≤ A by exact_mod_cast hA)
    (show (3:ℚ) ≤ q by exact_mod_cast hq) L
  dsimp only at hBounds
  rw [hBalance] at hBounds
  exact one_chain_multiplier_bound hc hU hq hA hX hBounds.1 hBounds.2

#print axioms chain_product_telescopes
#print axioms jump_bound_from_one_chain

end Erdos1052ChainResidues
