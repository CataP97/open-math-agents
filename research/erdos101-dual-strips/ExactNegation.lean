import DualArrangement
import OMAReductions.R_Erdos101_erdos_101_R6

/-! A direct negation of the registered dual sparsity child. -/

namespace Erdos101DualStrips

open Finset EuclideanGeometry
open scoped Classical

private noncomputable def toPlane : (Fin 2 → ℝ) ↪ ℝ² :=
  ⟨WithLp.toLp 2, fun _ _ h => congrArg (fun p : ℝ² => WithLp.ofLp p) h⟩

private theorem line_count_transport (m : ℕ) (q : ℝ²) :
    (((lines m).map toPlane).filter (fun a => q 1 = a 0 * q 0 - a 1)).card =
      ((lines m).filter (incident (WithLp.ofLp q))).card := by
  rw [Finset.filter_map, Finset.card_map]
  rfl

private theorem point_count_transport (m : ℕ) (a : ℝ²) :
    (((points m).map toPlane).filter (fun q => q 1 = a 0 * q 0 - a 1)).card =
      ((points m).filter (fun q => incident q (WithLp.ofLp a))).card := by
  rw [Finset.filter_map, Finset.card_map]
  rfl

set_option maxHeartbeats 1300000 in
theorem no_dual_sparsity : ¬ _root_.OMA.R_Erdos101_erdos_101_R6.H2 := by
  intro h
  let eta : ℝ := 1/1000000
  have hEta : 0 < eta := by norm_num [eta]
  obtain ⟨N, hN⟩ := h eta hEta
  let m := N+1
  let A := (lines m).map toPlane
  let Q := (points m).map toPlane
  have hCardA : A.card = (lines m).card := card_map _
  have hCardQ : Q.card = (points m).card := card_map _
  have hm : 0 < m := Nat.succ_pos _
  obtain ⟨hALow,hAHigh⟩ := line_card_bounds hm
  have hSize : N ≤ A.card := by
    rw [hCardA]
    exact (Nat.le_succ N).trans hALow
  have hA : (A.card:ℝ) ≤ 1000*(m:ℝ) := by
    rw [hCardA]
    exact_mod_cast hAHigh
  have hQ : (m:ℝ)^2 ≤ (Q.card:ℝ) := by
    rw [hCardQ]
    exact_mod_cast point_card_bound m
  have hCap (q : ℝ²) : (A.filter (fun a => q 1 = a 0*q 0-a 1)).card ≤ 4 := by
    change (((lines m).map toPlane).filter _).card ≤ 4
    rw [line_count_transport]
    exact concurrency_cap m (WithLp.ofLp q)
  have hFour (q : ℝ²) (hq : q ∈ Q) :
      (A.filter (fun a => q 1 = a 0*q 0-a 1)).card = 4 := by
    change (((lines m).map toPlane).filter _).card = 4
    rw [line_count_transport]
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hq
    exact fourfold_concurrency hp
  have hMin (a : ℝ²) (ha : a ∈ A) :
      eta * (A.card:ℝ) ≤ ((Q.filter fun q => q 1 = a 0*q 0-a 1).card:ℝ) := calc
    _ ≤ eta*(1000*(m:ℝ)) := mul_le_mul_of_nonneg_left hA hEta.le
    _ ≤ (m:ℝ) := by dsimp only [eta]; linarith [show (0:ℝ) ≤ (m:ℝ) by positivity]
    _ ≤ _ := by
      change (m:ℝ) ≤ ((((points m).map toPlane).filter _).card:ℝ)
      rw [point_count_transport]
      obtain ⟨p,hp,rfl⟩ := mem_map.mp ha
      exact_mod_cast min_line_degree hp
  have hSmall := hN A Q hSize hCap hFour hMin
  have hANonneg : (0:ℝ) ≤ (A.card:ℝ) := Nat.cast_nonneg A.card
  have hSquares : (A.card:ℝ)^2 ≤ (1000*(m:ℝ))^2 :=
    pow_le_pow_left₀ hANonneg hA 2
  have hLarge : eta*(A.card:ℝ)^2 ≤ (Q.card:ℝ) := calc
    _ ≤ eta*(1000*(m:ℝ))^2 := mul_le_mul_of_nonneg_left hSquares hEta.le
    _ = (m:ℝ)^2 := by dsimp only [eta]; ring
    _ ≤ _ := hQ
  exact (not_lt_of_ge hLarge) hSmall

#print axioms no_dual_sparsity

end Erdos101DualStrips
