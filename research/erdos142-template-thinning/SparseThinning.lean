import SpectralThinning
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-! The explicit sparse case from Behrend's lower bound for the Roth number. -/

namespace Erdos142TranslateThinning

open Finset

/-- A maximum three-term-progression-free template in the same interval
proves the thinning with constant four in the indicated density range. -/
theorem thinning_when_roth_large {A : Finset ℕ} {N : ℕ}
    (hN : 0 < N) (hA : A ⊆ Icc 1 N) (hAn : A.Nonempty)
    (hDensity : N * A.card ≤ rothNumberNat N ^ 2) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ m k : ℕ, 0 < m ∧ m ≤ 12^k ∧
      A.card^3 * 9^k * (B.card + modularTriples B N m) ≤ 4 * N * B.card^3 := by
  obtain ⟨S, hS, hCard, hFree⟩ := addRothNumber_spec (Icc 1 N)
  have hRoth : addRothNumber (Icc 1 N) = rothNumberNat N := by
    have hInterval : Icc 1 N = Ico 1 (N + 1) := by
      ext x
      simp only [mem_Icc, mem_Ico]
      omega
    rw [hInterval, addRothNumber_Ico]
    simp
  have hBound : N * A.card ≤ S.card^2 := by simpa [hCard, hRoth] using hDensity
  have hSn : S.Nonempty := by
    apply card_pos.mp
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.zero_pow (by decide)] at hBound
    exact (not_le_of_gt (Nat.mul_pos hN (card_pos.mpr hAn))) hBound
  refine translated_template_criterion (m := 1) (k := 0) hN hN hA hS hAn hSn
    (by decide) (by decide) ?_ ?_
  · intro d hd _ a ha ha1 ha2 x hx hx1 hx2
    have hEq := threeAPFree_iff_eq_right.mp hFree hx hx1 hx2 (by omega)
    omega
  · simp only [pow_zero, Nat.mul_one]
    have hSpan : (N + N - 1)^2 ≤ 4 * N^2 := by
      calc
        _ ≤ (N + N)^2 := Nat.pow_le_pow_left (Nat.sub_le _ _) _
        _ = _ := by ring
    calc
      _ ≤ A.card * (4 * N^2) := Nat.mul_le_mul_left _ hSpan
      _ = (4 * N) * (N * A.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hBound

/-- Behrend's bound supplies an explicit range for the same conclusion. -/
theorem thinning_when_behrend_large {A : Finset ℕ} {N : ℕ}
    (hN : 0 < N) (hA : A ⊆ Icc 1 N) (hAn : A.Nonempty)
    (hDensity : (A.card : ℝ) ≤ (N : ℝ) * Real.exp (-8 * Real.sqrt (Real.log (N : ℝ)))) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ m k : ℕ, 0 < m ∧ m ≤ 12^k ∧
      A.card^3 * 9^k * (B.card + modularTriples B N m) ≤ 4 * N * B.card^3 := by
  apply thinning_when_roth_large hN hA hAn
  have hExp :
      Real.exp (-8 * Real.sqrt (Real.log (N : ℝ))) =
        (Real.exp (-4 * Real.sqrt (Real.log (N : ℝ))))^2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hBound : (N : ℝ) * (A.card : ℝ) ≤ (rothNumberNat N : ℝ)^2 := by
    calc
      _ ≤ (N : ℝ) * ((N : ℝ) * Real.exp (-8 * Real.sqrt (Real.log (N : ℝ)))) :=
        mul_le_mul_of_nonneg_left hDensity (Nat.cast_nonneg _)
      _ = ((N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (N : ℝ))))^2 := by
        rw [hExp]
        ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (Behrend.roth_lower_bound (N := N)) _
  exact_mod_cast hBound

#print axioms thinning_when_roth_large
#print axioms thinning_when_behrend_large

end Erdos142TranslateThinning
