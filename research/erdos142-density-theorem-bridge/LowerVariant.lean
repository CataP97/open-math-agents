import CofinalDensity

/-! The quantitative density bound implies the exact little-o variant of Erdős 142. -/

namespace Erdos142QuantitativeAdapter

open Asymptotics Filter Real OAI.Erdos3
open scoped Topology

theorem max_card_mono_length {k l : ℕ} (hk : 1 < k) (hkl : k ≤ l) (N : ℕ) :
    Erdos142.r k N ≤ Erdos142.r l N := by
  change Set.IsAPOfLengthFree.maxCard k N ≤ Set.IsAPOfLengthFree.maxCard l N
  rw [max_card_eq hk, max_card_eq (hk.trans_le hkl)]
  obtain ⟨S, sub, free, card⟩ := exists_extremalSet (show 0 < k by omega) N
  rw [← card]
  exact card_le_extremalNumber sub (free.of_le hkl)

theorem little_o_of_double_log_bound {f : ℕ → ℝ} (nonneg : ∀ N, 0 ≤ f N)
    {A D : ℝ} (hA : 1 < A) (hD : 0 < D)
    (bound : ∀ᶠ N : ℕ in atTop, f N ≤ (N : ℝ) * exp (-D * (log (log N))^A)) :
    f =o[atTop] (fun N : ℕ => (N : ℝ) / log N) := by
  let t (N : ℕ) : ℝ := log (log (N : ℝ))
  have ht : Tendsto t atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hp := (tendsto_rpow_atTop (show 0 < A - 1 by linarith)).comp ht
  have hsmall : Tendsto (fun N => exp (-t N)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [bound, eventually_gt_atTop (1 : ℕ), ht.eventually_gt_atTop 0,
    hp.eventually_ge_atTop (2 / D), hsmall.eventually (gt_mem_nhds hc)] with N hN one tp power small
  have lp : 0 < log (N : ℝ) := log_pos (by exact_mod_cast one)
  have scale : 0 ≤ (N : ℝ) / log N := div_nonneg (Nat.cast_nonneg N) lp.le
  have pay : 2 ≤ D * (t N)^(A-1) := by
    have paid := (div_le_iff₀ hD).mp power
    simpa only [Function.comp_apply, mul_comm] using paid
  have split : (t N)^A = (t N)^(A-1) * t N := by
    calc
      _ = (t N)^((A-1)+1) := by rw [sub_add_cancel]
      _ = _ := by rw [rpow_add tp, rpow_one]
  have double : 2 * t N ≤ D * (t N)^A := by
    rw [split, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right pay tp.le
  have log_exp : exp (t N) = log (N : ℝ) := exp_log lp
  rw [Real.norm_of_nonneg (nonneg N), Real.norm_of_nonneg scale]
  calc
    f N ≤ (N : ℝ) * exp (-D * (t N)^A) := hN
    _ = ((N : ℝ) / log N) * exp (t N - D * (t N)^A) := by
      rw [sub_eq_add_neg, exp_add, log_exp]
      field_simp
    _ ≤ ((N : ℝ) / log N) * exp (-t N) := by
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) scale
    _ ≤ c * ((N : ℝ) / log N) := by
      rw [mul_comm c]
      exact mul_le_mul_of_nonneg_left small.le scale

theorem lower_variant_of_quantitative (h : QuantitativeDensityTheorem) :
    type_of% @Erdos142.erdos_142.variants.lower := by
  intro k hk
  let l := max k 3
  obtain ⟨A, D, ha, hd, bound⟩ := fixed_length_bound h (k := l) (le_max_right _ _)
  refine little_o_of_double_log_bound (fun _ => by positivity) ha hd ?_
  filter_upwards [bound] with N hN
  have hkl : (Erdos142.r k N : ℝ) ≤ Erdos142.r l N := by
    exact_mod_cast max_card_mono_length hk (le_max_left _ _) N
  exact hkl.trans hN

#print axioms Erdos142QuantitativeAdapter.max_card_mono_length
#print axioms Erdos142QuantitativeAdapter.little_o_of_double_log_bound
#print axioms Erdos142QuantitativeAdapter.lower_variant_of_quantitative

end Erdos142QuantitativeAdapter
