import BoundedDuality
import MergedPruning

/-! The bounded-parallel dual core conjecture is exactly equivalent to Erdős 101. -/

namespace Erdos101BoundedDuality

open EuclideanGeometry Finset Filter Asymptotics
open scoped Classical
open OMA.R_Erdos101_erdos_101_R6 (four_lines_finite duality_four_fold_concurrency)

/-- The registered H2 with the omitted parallel-class cap restored. -/
def CorrectedCore : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ (A Q : Finset ℝ²), N ≤ A.card → ParallelCap A → ConcurrencyCap A →
      (∀ q ∈ Q, (A.filter (incident q)).card=4) →
      (∀ a ∈ A, η*(A.card:ℝ) ≤ ((Q.filter fun q => incident q a).card:ℝ)) →
      (Q.card:ℝ) < η*(A.card:ℝ)^2

private theorem rich_lines_square_bound (A : Finset ℝ²) :
    (linesWithPointsFor 4 (A : Set ℝ²)).ncard ≤ A.card^2 := by
  let L := (four_lines_finite A).toFinset
  let pairs := (A ×ˢ A).image (fun p => line[ℝ,p.1,p.2])
  have hSub : L ⊆ pairs := by
    intro l hl
    obtain ⟨⟨a,ha,b,hb,_,he⟩,_⟩ := (four_lines_finite A).mem_toFinset.mp hl
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,he⟩
  rw [Set.ncard_eq_toFinset_card _ (four_lines_finite A)]
  exact (card_le_card hSub).trans (card_image_le.trans_eq (by rw [card_product,pow_two]))

private theorem rich_lines_le_max {A : Finset ℝ²} (h : NonCollinearFor 5 (A : Set ℝ²)) :
    (linesWithPointsFor 4 (A : Set ℝ²)).ncard ≤ Erdos101.numLinesWithFourPointMax A.card := by
  unfold Erdos101.numLinesWithFourPointMax
  apply le_csSup
  · refine ⟨A.card^2,?_⟩
    intro x hx
    obtain ⟨S,hS,hFin,_hNC,rfl⟩ := hx
    let B := hFin.toFinset
    have hBA : (B : Set ℝ²)=S := hFin.coe_toFinset
    have hB : B.card=A.card := (Set.ncard_eq_toFinset_card S hFin).symm.trans hS
    simpa only [hBA,hB] using rich_lines_square_bound B
  · exact ⟨(A : Set ℝ²),Set.ncard_coe_finset A,A.finite_toSet,h,rfl⟩

theorem root_implies_corrected (h : type_of% @Erdos101.erdos_101) : CorrectedCore := by
  intro η hη
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((isLittleO_iff.mp h) (half_pos hη))
  refine ⟨max N 1,?_⟩
  intro A Q hSize hPar hConc hFour _hDegrees
  have hAt : N ≤ A.card := (le_max_left _ _).trans hSize
  have hOne : 1 ≤ A.card := (le_max_right _ _).trans hSize
  have hAPos : (0:ℝ) < (A.card:ℝ) := Nat.cast_pos.mpr (by omega)
  have hBound := hN A.card hAt
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (sq_nonneg _)] at hBound
  have hQ := (dual_count_le_rich_lines A Q hFour).trans (rich_lines_le_max (noncollinear_of_caps hPar hConc))
  have hDec : (η/2)*(A.card:ℝ)^2 < η*(A.card:ℝ)^2 :=
    mul_lt_mul_of_pos_right (half_lt_self hη) (pow_pos hAPos 2)
  exact ((Nat.cast_le.mpr hQ).trans hBound).trans_lt hDec

private theorem configuration_bound
    (hCore : CorrectedCore) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤ ε*(S.card:ℝ)^2 := by
  obtain ⟨η,hη,N₁,hPrune⟩ := OMA.solution (ε/2) (half_pos hε)
  obtain ⟨N₂,hSparse⟩ := hCore η hη
  obtain ⟨K₁,hK₁⟩ := exists_nat_gt ((N₂:ℝ)/η)
  obtain ⟨K₂,hK₂⟩ := exists_nat_gt (2/ε)
  refine ⟨max N₁ (max K₁ K₂),?_⟩
  intro S hSize hNC
  by_contra! hLarge
  obtain ⟨Q,hQadd,hConc,hFour⟩ := duality_four_fold_concurrency hNC
  have hN₁ : N₁ ≤ S.card := (le_max_left _ _).trans hSize
  have hK₁S : K₁ ≤ S.card := ((le_max_left _ _).trans (le_max_right _ _)).trans hSize
  have hK₂S : K₂ ≤ S.card := ((le_max_right _ _).trans (le_max_right _ _)).trans hSize
  have hScale : (S.card:ℝ) ≤ (ε/2)*(S.card:ℝ)^2 := by
    have hDiv : 2/ε < (S.card:ℝ) := hK₂.trans_le (by exact_mod_cast hK₂S)
    have hLargeS := (div_lt_iff₀ hε).mp hDiv
    have hSNonneg : 0 ≤ (S.card:ℝ) := Nat.cast_nonneg _
    nlinarith
  have hQaddReal : ((linesWithPointsFor 4 (S : Set ℝ²)).ncard:ℝ) ≤ (Q.card:ℝ)+(S.card:ℝ) := by
    exact_mod_cast hQadd
  have hDense : (ε/2)*(S.card:ℝ)^2 ≤ (Q.card:ℝ) := by linarith
  obtain ⟨A',Q',hAS,_,hASize,hQDense,hQFour,hDeg⟩ := hPrune S Q hN₁ hConc hFour hDense
  have hAAt : N₂ ≤ A'.card := by
    have hDiv : (N₂:ℝ)/η < (S.card:ℝ) := hK₁.trans_le (by exact_mod_cast hK₁S)
    have hLt := (div_lt_iff₀ hη).mp hDiv
    have hLe : (N₂:ℝ) ≤ (A'.card:ℝ) := by linarith
    exact_mod_cast hLe
  have hPar : ParallelCap A' := parallel_mono hAS (parallel_of_noncollinear hNC)
  have hC : ConcurrencyCap A' := concurrency_mono hAS hConc
  have hLt := hSparse A' Q' hAAt hPar hC hQFour hDeg
  linarith

theorem corrected_implies_root (hCore : CorrectedCore) : type_of% @Erdos101.erdos_101 := by
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨N,hBound⟩ := configuration_bound hCore ε hε
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (sq_nonneg _)]
  have hMax : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε*(n:ℝ)^2⌋₊ := by
    apply csSup_le'
    rintro b ⟨S,hCard,hFin,hNC,rfl⟩
    let T := hFin.toFinset
    have hEq : (T : Set ℝ²)=S := hFin.coe_toFinset
    have hT : T.card=n := (Set.ncard_eq_toFinset_card S hFin).symm.trans hCard
    apply Nat.le_floor
    have h := hBound T (hT ▸ hn) (hEq ▸ hNC)
    simpa only [hEq,hT] using h
  exact (Nat.cast_le.mpr hMax).trans (Nat.floor_le (mul_nonneg hε.le (sq_nonneg _)))

/-- The corrected dual statement and the original asymptotic are equivalent. -/
theorem root_iff_corrected : (type_of% @Erdos101.erdos_101) ↔ CorrectedCore :=
  ⟨root_implies_corrected,corrected_implies_root⟩

#print axioms Erdos101BoundedDuality.root_iff_corrected

end Erdos101BoundedDuality
