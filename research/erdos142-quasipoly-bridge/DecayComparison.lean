import Mathlib

/-! A stretched logarithmic exponential dominates every fixed double-logarithmic exponent. -/

namespace Erdos142QuasipolyBridge

open Filter
open scoped Topology

theorem weaken_stretched_log {C c eps A D : ℝ}
    (hC : 0 < C) (hc : 0 < c) (heps : 0 < eps) (hA : 0 < A) :
    ∀ᶠ x : ℝ in atTop,
      C*x*Real.exp (-c*(Real.log x)^eps) ≤
        x*Real.exp (-D*(Real.log (Real.log x))^A) := by
  let t (x : ℝ) := Real.log (Real.log x)
  have ht : Tendsto t atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hratio : Tendsto (fun x => Real.exp (eps*t x)/(t x)^A) atTop atTop :=
    (tendsto_exp_mul_div_rpow_atTop A eps heps).comp ht
  filter_upwards [ht.eventually_ge_atTop 1,
    hratio.eventually_ge_atTop ((D+max 0 (Real.log C))/c),
    eventually_gt_atTop (1:ℝ)] with x ht1 hEnough hx
  have ht0 : 0 < t x := zero_lt_one.trans_le ht1
  have hp : 0 < (t x)^A := Real.rpow_pos_of_pos ht0 _
  have hp1 : 1 ≤ (t x)^A := Real.one_le_rpow ht1 hA.le
  have scaled := (le_div_iff₀ hp).mp hEnough
  rw [div_mul_eq_mul_div] at scaled
  have hpay := (div_le_iff₀ hc).mp scaled
  rw [add_mul,mul_comm (Real.exp (eps*t x)) c] at hpay
  have hconstant : Real.log C ≤ max 0 (Real.log C)*(t x)^A := calc
    _ ≤ max 0 (Real.log C) := le_max_right _ _
    _ = max 0 (Real.log C)*1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hp1 (le_max_left _ _)
  have hlog : (Real.log x)^eps = Real.exp (eps*t x) := by
    rw [Real.rpow_def_of_pos (Real.log_pos hx)]
    unfold t
    rw [mul_comm]
  have hexponent : Real.log C + (-c*(Real.log x)^eps) ≤ -D*(t x)^A := by
    rw [hlog]
    linarith only [hconstant,hpay]
  calc
    C*x*Real.exp (-c*(Real.log x)^eps) =
        x*Real.exp (Real.log C+(-c*(Real.log x)^eps)) := by
      rw [Real.exp_add,Real.exp_log hC]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent)
      (zero_le_one.trans hx.le)

theorem eventually_loglog_of_stretched_log {f : ℕ → ℝ} {C c eps A D : ℝ}
    (hC : 0 < C) (hc : 0 < c) (heps : 0 < eps) (hA : 0 < A)
    (hf : ∀ᶠ N : ℕ in atTop,
      f N ≤ C*(N:ℝ)*Real.exp (-c*(Real.log (N:ℝ))^eps)) :
    ∀ᶠ N : ℕ in atTop,
      f N ≤ (N:ℝ)*Real.exp (-D*(Real.log (Real.log (N:ℝ)))^A) := by
  have hCast : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hguarantee := hCast.eventually (weaken_stretched_log (D:=D) hC hc heps hA)
  filter_upwards [hf,hguarantee] with N h1 h2 using h1.trans h2

#print axioms weaken_stretched_log
#print axioms eventually_loglog_of_stretched_log

end Erdos142QuasipolyBridge
