import DecayComparison
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R3

/-! Conditional conversion of the preprint's quantitative statement to the exact registered step. -/

namespace Erdos142QuasipolyBridge

open Filter
open scoped Topology

/-- The quantitative input is the statement of Theorem 1.1 in the preprint.
This definition records the input rather than asserting its formal proof. -/
def QuantitativeInput : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C c eps : ℝ, 0 < C ∧ 0 < c ∧ 0 < eps ∧
    ∀ N : ℕ, 2 ≤ N →
      (Erdos142.r k N : ℝ) ≤ C*(N:ℝ)*Real.exp (-c*(Real.log (N:ℝ))^eps)

theorem every_fixed_length (h : QuantitativeInput) {k : ℕ} (hk : 3 ≤ k)
    {A D : ℝ} (hA : 0 < A) :
    ∀ᶠ N : ℕ in atTop,
      (Erdos142.r k N : ℝ) ≤ (N:ℝ)*Real.exp (-D*(Real.log (Real.log (N:ℝ)))^A) := by
  obtain ⟨C,c,eps,hC,hc,heps,hN⟩ := h k hk
  apply eventually_loglog_of_stretched_log hC hc heps hA
  filter_upwards [eventually_ge_atTop (2:ℕ)] with N hN2 using hN N hN2

theorem registered_cofinal_step (h : QuantitativeInput) :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R3.H2 := by
  intro K
  let k := max K 5
  have hk5 : 5 ≤ k := le_max_right _ _
  have hk3 : 3 ≤ k := (by decide : 3 ≤ 5).trans hk5
  exact ⟨k,le_max_left _ _,hk5,2,1,by norm_num,by norm_num,
    every_fixed_length h hk3 (A:=2) (D:=1) (by norm_num)⟩

#print axioms every_fixed_length
#print axioms registered_cofinal_step

end Erdos142QuasipolyBridge
