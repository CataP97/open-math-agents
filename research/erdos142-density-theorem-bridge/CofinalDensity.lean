import ExtremalIdentification
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R3

/-! Transfer the public double-logarithmic density bound to the registered cofinal step. -/

namespace Erdos142QuantitativeAdapter

open Filter
open OAI.Erdos3

theorem fixed_length_bound (h : QuantitativeDensityTheorem) {k : ℕ} (hk : 3 ≤ k) :
    ∃ A D : ℝ, 1 < A ∧ 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      (Erdos142.r k N : ℝ) ≤ (N : ℝ) * Real.exp (-D * (Real.log (Real.log N)) ^ A) := by
  obtain ⟨C, c, η, hC, hc, hη, bound⟩ := h k hk
  have hA : 1 < 1 + η := by linarith
  have hD : 0 < c / 2 := by positivity
  refine ⟨1 + η, c / 2, hA, hD, ?_⟩
  have ht : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hp := (tendsto_rpow_atTop (show 0 < 1 + η by linarith)).comp ht
  filter_upwards [eventually_ge_atTop (3 : ℕ),
    hp.eventually_ge_atTop (Real.log C / (c / 2))] with N hN large
  rw [show Erdos142.r k N = extremalNumber k N from max_card_eq (by omega) N]
  have pay := (div_le_iff₀ hD).mp large
  dsimp at pay
  calc
    _ ≤ C * N * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η)) := bound N hN
    _ = (N : ℝ) * Real.exp (Real.log C + (-c * (Real.log (Real.log N)) ^ (1 + η))) := by
      rw [Real.exp_add, Real.exp_log hC]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

theorem cofinal_of_quantitative (h : QuantitativeDensityTheorem) :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R3.H2 := by
  intro K
  let k := max K 5
  have k5 : 5 ≤ k := le_max_right _ _
  obtain ⟨A, D, hA, hD, hbound⟩ := fixed_length_bound h (k := k) (by omega)
  exact ⟨k, le_max_left _ _, k5, A, D, hA, hD, hbound⟩

#print axioms Erdos142QuantitativeAdapter.fixed_length_bound
#print axioms Erdos142QuantitativeAdapter.cofinal_of_quantitative

end Erdos142QuantitativeAdapter
