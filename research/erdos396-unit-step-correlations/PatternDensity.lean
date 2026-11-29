import PrimeTransfer
import ModeratePrimeTails

/-! A density-zero exception set uniform over the patterns in a fixed width. -/

namespace Erdos396UnitStepCorrelations

open Finset
open scoped Classical

def smallPrimes (w : ℕ) : Finset ℕ :=
  (range (2*w+1)).filter Nat.Prime

noncomputable def smallFailures (N w demandWidth : ℕ) : Finset ℕ :=
  (range N).filter fun n =>
    ∃ p ∈ smallPrimes w,
      n.centralBinom.factorization p < (n.descFactorial demandWidth).factorization p

/-- The same finite set of endpoints covers exceptions for every offset pattern. -/
noncomputable def exceptionalEndpoints (N w : ℕ) : Finset ℕ :=
  smallFailures N w w ∪
    (range w).biUnion (fun i => (smallFailures N w 1).image (fun m => m+i))

theorem eventually_few_exceptions (w C : ℕ) :
    ∃ L : ℕ, ∀ N ≥ L, C*(exceptionalEndpoints N w).card ≤ N := by
  obtain ⟨LWindow, hWindow⟩ := Erdos396ModeratePrimeTails.finite_prime_failures_density_zero
    (smallPrimes w) (fun _ hp => (mem_filter.mp hp).2) w (C*(w+1))
  obtain ⟨LPoint, hPoint⟩ := Erdos396ModeratePrimeTails.finite_prime_failures_density_zero
    (smallPrimes w) (fun _ hp => (mem_filter.mp hp).2) 1 (C*(w+1))
  refine ⟨max LWindow LPoint, fun N hN => ?_⟩
  have hW : (C*(w+1))*(smallFailures N w w).card ≤ N :=
    hWindow N ((le_max_left _ _).trans hN)
  have hP : (C*(w+1))*(smallFailures N w 1).card ≤ N :=
    hPoint N ((le_max_right _ _).trans hN)
  have hCenters : ((range w).biUnion fun i =>
      (smallFailures N w 1).image fun m => m+i).card ≤ w*(smallFailures N w 1).card := by
    calc
      _ ≤ ∑ i ∈ range w, ((smallFailures N w 1).image fun m => m+i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ range w, (smallFailures N w 1).card :=
        sum_le_sum fun _ _ => card_image_le
      _ = _ := by simp
  have hTotal : (C*(w+1))*(exceptionalEndpoints N w).card ≤ (w+1)*N := calc
    _ ≤ (C*(w+1))*((smallFailures N w w).card + w*(smallFailures N w 1).card) :=
      Nat.mul_le_mul_left _ (card_union_le _ _ |>.trans (Nat.add_le_add_left hCenters _))
    _ = (C*(w+1))*(smallFailures N w w).card +
        w*((C*(w+1))*(smallFailures N w 1).card) := by ring
    _ ≤ N + w*N := Nat.add_le_add hW (Nat.mul_le_mul_left _ hP)
    _ = _ := by ring
  have hScaled : (w+1)*(C*(exceptionalEndpoints N w).card) ≤ (w+1)*N := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm C (w+1)] using hTotal
  exact Nat.le_of_mul_le_mul_left hScaled (Nat.succ_pos _)

theorem agreement_outside_exceptions {offsets : Finset ℕ} {N w n : ℕ}
    (hOffsets : offsets ⊆ range w) (hw : w ≤ n) (hn : n < N)
    (hGood : n ∉ exceptionalEndpoints N w) :
    patternSuccess offsets n ↔ centeredSuccess offsets n := by
  apply pattern_iff_centered hOffsets hw
  · intro p hp hSmall
    by_contra! hBad
    have hMem : p ∈ smallPrimes w := mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
    exact hGood (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hn, p, hMem, hBad⟩))
  · intro i hi p hp hSmall
    by_contra! hBad
    have hMem : p ∈ smallPrimes w := mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
    have hiR := hOffsets hi
    have hiw := mem_range.mp hiR
    have hPoint : n-i ∈ smallFailures N w 1 := mem_filter.mpr
      ⟨mem_range.mpr (by omega), p, hMem, by simpa [Nat.descFactorial_one] using hBad⟩
    have hImage : n ∈ (smallFailures N w 1).image (fun m => m+i) :=
      mem_image.mpr ⟨n-i, hPoint, by omega⟩
    exact hGood (mem_union_right _ (mem_biUnion.mpr ⟨i, hiR, hImage⟩))

noncomputable def patternEndpoints (s : Finset ℕ) (w : ℕ) (offsets : Finset ℕ) : Finset ℕ :=
  s.filter fun n => w ≤ n ∧ patternSuccess offsets n

noncomputable def centeredEndpoints (s : Finset ℕ) (w : ℕ) (offsets : Finset ℕ) : Finset ℕ :=
  s.filter fun n => w ≤ n ∧ centeredSuccess offsets n

theorem disagreement_subset_exceptions {offsets s : Finset ℕ} {N w : ℕ}
    (hOffsets : offsets ⊆ range w) (hs : s ⊆ range N) :
    (patternEndpoints s w offsets \ centeredEndpoints s w offsets) ∪
      (centeredEndpoints s w offsets \ patternEndpoints s w offsets) ⊆
        exceptionalEndpoints N w := by
  intro n hn
  by_contra hGood
  rcases mem_union.mp hn with hLeft | hRight
  · obtain ⟨hPattern, hNotCentered⟩ := mem_sdiff.mp hLeft
    obtain ⟨hns, hw, hP⟩ := mem_filter.mp hPattern
    exact hNotCentered (mem_filter.mpr ⟨hns, hw,
      (agreement_outside_exceptions hOffsets hw (mem_range.mp (hs hns)) hGood).mp hP⟩)
  · obtain ⟨hCentered, hNotPattern⟩ := mem_sdiff.mp hRight
    obtain ⟨hns, hw, hC⟩ := mem_filter.mp hCentered
    exact hNotPattern (mem_filter.mpr ⟨hns, hw,
      (agreement_outside_exceptions hOffsets hw (mem_range.mp (hs hns)) hGood).mpr hC⟩)

/-- Uniform in the pattern and in any subset of the sampled interval.
In particular the same density-zero exceptional set works in every
residue class, with density measured relative to the ambient interval. -/
theorem disagreement_density_zero (w C : ℕ) :
    ∃ L : ℕ, ∀ N ≥ L, ∀ offsets s : Finset ℕ, offsets ⊆ range w → s ⊆ range N →
      C*((patternEndpoints s w offsets \ centeredEndpoints s w offsets) ∪
        (centeredEndpoints s w offsets \ patternEndpoints s w offsets)).card ≤ N := by
  obtain ⟨L, hL⟩ := eventually_few_exceptions w C
  exact ⟨L, fun N hN _ _ hOffsets hs =>
    (Nat.mul_le_mul_left C (card_le_card (disagreement_subset_exceptions hOffsets hs))).trans
      (hL N hN)⟩

#print axioms eventually_few_exceptions
#print axioms agreement_outside_exceptions
#print axioms disagreement_density_zero

end Erdos396UnitStepCorrelations
