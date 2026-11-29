import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1
import CubicFamily

/-! A kernel-checked negation of the exact extraction child reported in issue 50301. -/

namespace Erdos101CubicChart

open EuclideanGeometry

/-- The construction witnesses failure of the actual registered H2 at
every threshold, with fixed degree three and density 1/36. -/
theorem not_registered_chart_extraction :
    ¬ _root_.OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h
  obtain ⟨N,hN⟩ := h 3 (1/36) (by norm_num)
  let m := N+1
  have hm : 0 < m := by omega
  have hLarge : N ≤ 6*m := by dsimp [m]; omega
  have hOutput := hN (6*m) hLarge (chartPoints m) (chart_points_card_le m hm)
    cubicPolynomial cubic_polynomial_irreducible
    (by rw [cubic_polynomial_degree]; decide) (le_of_eq cubic_polynomial_degree)
    (chart_points_on_curve m) (chartTriples m) (chart_triples_density m)
    (chart_triples_on_distinct_lines m) (chart_triples_regular m)
  obtain ⟨_,r,α,β,_,_,_,_,hr,hTail⟩ := hOutput
  dsimp only at hTail
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hSeparation,_⟩ := hTail
  have hZero : (0:ℝ) ∈ Set.Ioo (-r) r := ⟨by linarith,hr⟩
  have hHalf : r/2 ∈ Set.Ioo (-r) r := ⟨by linarith,by linarith⟩
  let p₁ : ℝ² := !₂[0,α 0]
  let p₂ : ℝ² := !₂[r/2,α (r/2)]
  let q : ℝ² := !₂[0,β 0]
  have hNe : p₁ ≠ p₂ := by
    intro he
    have hX := congrArg (fun p : ℝ² => p 0) he
    change (0:ℝ)=r/2 at hX
    linarith
  exact hSeparation ⊤ p₁ p₂ q hNe (by simp) (by simp) (by simp) 0 hZero (r/2) hHalf 0 hZero
    (Or.inl ⟨rfl,rfl,Or.inl rfl⟩)

example : ¬ _root_.OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1.H2 :=
  _root_.Erdos101CubicChart.not_registered_chart_extraction

#print axioms not_registered_chart_extraction

end Erdos101CubicChart
