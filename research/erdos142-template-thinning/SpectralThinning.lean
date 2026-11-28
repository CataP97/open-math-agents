import TranslateThinning
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Data.Real.Basic

/-! Averaging three-term progression counts over translated intersections. -/

namespace Erdos142TranslateThinning

open Finset

def modularTriples (A : Finset ℕ) (N m : ℕ) : ℕ :=
  ((A ×ˢ Icc 1 N).filter
    (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2*p.2 ∈ A ∧ m ∣ p.2)).card

/-- Count three-term progressions by their positive step. -/
theorem modular_triples_by_step (A : Finset ℕ) (N m : ℕ) :
    modularTriples A N m =
      ∑ d ∈ (Icc 1 N).filter (fun d => m ∣ d), (stepStarts A d).card := by
  rw [← card_sigma]
  apply card_equiv
    { toFun := fun p : ℕ × ℕ => (⟨p.2, p.1⟩ : Σ _ : ℕ, ℕ)
      invFun := fun p => (p.2, p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  intro p
  simp only [mem_filter, mem_product, mem_sigma, stepStarts, Equiv.coe_fn_mk]
  tauto

/-- The total number of progressions over shifts is the inner product of
the two step counts restricted to steps divisible by the modulus. -/
theorem sum_modular_triples_over_shifts {A S : Finset ℕ} {N M m : ℕ}
    (hA : A ⊆ Icc 1 N) (hS : S ⊆ Icc 1 M) :
    (∑ t ∈ Icc 1 (N + M - 1), modularTriples (translateSlice A S M t) N m) =
      ∑ d ∈ (Icc 1 N).filter (fun d => m ∣ d),
        (stepStarts A d).card * (stepStarts S d).card := by
  simp only [modular_triples_by_step, stepStarts_translate]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  exact sum_translate_card ((filter_subset _ _).trans hA) ((filter_subset _ _).trans hS)

private theorem sum_cube_le_card_sq_mul_sum_cube {α : Type*} (s : Finset α)
    (hNonempty : s.Nonempty) (f : α → ℕ) :
    (∑ x ∈ s, f x)^3 ≤ s.card^2 * (∑ x ∈ s, (f x)^3) := by
  let size : ℝ := s.card
  have hSizeNat : 0 < s.card := card_pos.mpr hNonempty
  have hSize : 0 < size := by
    change (0 : ℝ) < (s.card : ℝ)
    exact_mod_cast hSizeNat
  have hWeights : ∑ _i ∈ s, size⁻¹ = 1 := by
    simp only [sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ hSize.ne'
  have hJ := (convexOn_pow (𝕜 := ℝ) 3).map_sum_le (t := s)
    (w := fun _ => size⁻¹) (p := fun i => (f i : ℝ))
    (fun _ _ => inv_nonneg.mpr hSize.le) hWeights (fun i _ => Set.mem_Ici.mpr (Nat.cast_nonneg (f i)))
  simp only [smul_eq_mul, ← mul_sum] at hJ
  have hRatio : ((∑ x ∈ s, (f x : ℝ)) / size)^3 ≤
      (∑ x ∈ s, (f x : ℝ)^3) / size := by
    simpa only [div_eq_mul_inv, mul_comm _ size⁻¹] using hJ
  rw [div_pow] at hRatio
  have hCross := (div_le_div_iff₀ (pow_pos hSize 3) hSize).mp hRatio
  have hTarget : (∑ x ∈ s, (f x : ℝ))^3 ≤ size^2 * (∑ x ∈ s, (f x : ℝ)^3) := by
    apply le_of_mul_le_mul_right ?_ hSize
    calc
      _ ≤ _ := hCross
      _ = _ := by ring
  dsimp [size] at hTarget
  exact_mod_cast hTarget

/-- Total translates' points and progressions, expressed in the original two sets. -/
def combinedMass (A S : Finset ℕ) (N m : ℕ) : ℕ :=
  A.card * S.card + ∑ d ∈ (Icc 1 N).filter (fun d => m ∣ d),
    (stepStarts A d).card * (stepStarts S d).card

/-- Shifts at which the two sets intersect. -/
def activeShifts (A S : Finset ℕ) (N M : ℕ) : Finset ℕ :=
  (Icc 1 (N + M - 1)).filter (fun t => (translateSlice A S M t).Nonempty)

/-- Some nonempty intersection attains the ratio bounded by the shift
average of the numerator and the cubic mean of its cardinality. -/
theorem exists_slice_with_bounded_score {A S : Finset ℕ} {N M m : ℕ}
    (hN : 0 < N) (hM : 0 < M) (hA : A ⊆ Icc 1 N) (hS : S ⊆ Icc 1 M)
    (hAn : A.Nonempty) (hSn : S.Nonempty) :
    ∃ t ∈ activeShifts A S N M,
      (A.card * S.card)^3 *
        ((translateSlice A S M t).card + modularTriples (translateSlice A S M t) N m) ≤
      (activeShifts A S N M).card^2 * combinedMass A S N m *
        (translateSlice A S M t).card^3 := by
  let shifts := Icc 1 (N + M - 1)
  let active := activeShifts A S N M
  let slice := translateSlice A S M
  let size := fun t => (slice t).card
  let cost := fun t => size t + modularTriples (slice t) N m
  let pairs := A.card * S.card
  let mass := combinedMass A S N m
  change ∃ t ∈ active, pairs^3 * cost t ≤ active.card^2 * mass * (size t)^3
  obtain ⟨t, ht, hLarge⟩ := exists_large_translate hN hM hA hS
  have htPos : 0 < size t := by
    apply Nat.pos_of_ne_zero
    intro hZero
    change pairs ≤ (N + M - 1) * size t at hLarge
    rw [hZero, Nat.mul_zero] at hLarge
    exact (not_le_of_gt (Nat.mul_pos (card_pos.mpr hAn) (card_pos.mpr hSn))) hLarge
  have hNonempty : active.Nonempty := ⟨t, mem_filter.mpr ⟨ht, card_pos.mp htPos⟩⟩
  have sum_on_active (f : ℕ → ℕ) (hZero : ∀ t, slice t = ∅ → f t = 0) :
      (∑ t ∈ active, f t) = ∑ t ∈ shifts, f t := by
    apply sum_subset (filter_subset _ _)
    intro t ht hNot
    exact hZero t (not_nonempty_iff_eq_empty.mp (fun h => hNot (mem_filter.mpr ⟨ht, h⟩)))
  have hPairs : ∑ t ∈ active, size t = pairs := by
    rw [sum_on_active size (fun t h => by simp [size, h])]
    exact sum_translate_card hA hS
  have hMass : ∑ t ∈ active, cost t = mass := by
    rw [sum_on_active cost (fun t h => by simp [cost, size, modularTriples, h])]
    simp only [cost, sum_add_distrib]
    rw [show (∑ t ∈ shifts, size t) = pairs from sum_translate_card hA hS,
      sum_modular_triples_over_shifts hA hS]
    rfl
  have hJensen : pairs^3 ≤ active.card^2 * ∑ t ∈ active, (size t)^3 := by
    rw [← hPairs]
    exact sum_cube_le_card_sq_mul_sum_cube active hNonempty size
  by_contra hNot
  have hStrict (t : ℕ) (ht : t ∈ active) :
      active.card^2 * mass * (size t)^3 < pairs^3 * cost t :=
    lt_of_not_ge (fun h => hNot ⟨t, ht, h⟩)
  have hSum := sum_lt_sum_of_nonempty hNonempty hStrict
  simp only [← mul_sum, hMass] at hSum
  have hOpposite : pairs^3 * mass ≤ active.card^2 * mass * (∑ t ∈ active, (size t)^3) := by
    calc
      _ ≤ (active.card^2 * (∑ t ∈ active, (size t)^3)) * mass :=
        Nat.mul_le_mul_right _ hJensen
      _ = _ := by ac_rfl
  exact (not_lt_of_ge hOpposite) hSum

/-- A template may contain progressions. Its overlap in the step counts
determines a sufficient bound for the thinning requested in the reduction. -/
theorem translated_template_with_overlap {A S : Finset ℕ} {N M L m k : ℕ}
    (hN : 0 < N) (hM : 0 < M) (hA : A ⊆ Icc 1 N) (hS : S ⊆ Icc 1 M)
    (hAn : A.Nonempty) (hSn : S.Nonempty) (hm : 0 < m) (hmk : m ≤ 12^k)
    (hThreshold : A.card^3 * 9^k * ((activeShifts A S N M).card^2 * combinedMass A S N m) ≤
      L * N * (A.card * S.card)^3) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ m k : ℕ, 0 < m ∧ m ≤ 12^k ∧
      A.card^3 * 9^k * (B.card + modularTriples B N m) ≤ L * N * B.card^3 := by
  obtain ⟨t, ht, hScore⟩ :=
    exists_slice_with_bounded_score (m := m) hN hM hA hS hAn hSn
  let B := translateSlice A S M t
  refine ⟨B, filter_subset _ _, (mem_filter.mp ht).2, m, k, hm, hmk, ?_⟩
  have hPositive : 0 < (A.card * S.card)^3 :=
    pow_pos (Nat.mul_pos (card_pos.mpr hAn) (card_pos.mpr hSn)) _
  apply Nat.le_of_mul_le_mul_right ?_ hPositive
  calc
    _ = A.card^3 * 9^k * ((A.card * S.card)^3 * (B.card + modularTriples B N m)) :=
      by ac_rfl
    _ ≤ A.card^3 * 9^k * ((activeShifts A S N M).card^2 * combinedMass A S N m * B.card^3) :=
      Nat.mul_le_mul_left _ hScore
    _ = (A.card^3 * 9^k * ((activeShifts A S N M).card^2 * combinedMass A S N m)) * B.card^3 :=
      by ac_rfl
    _ ≤ (L * N * (A.card * S.card)^3) * B.card^3 := Nat.mul_le_mul_right _ hThreshold
    _ = _ := by ac_rfl

#print axioms sum_modular_triples_over_shifts
#print axioms exists_slice_with_bounded_score
#print axioms translated_template_with_overlap

end Erdos142TranslateThinning
