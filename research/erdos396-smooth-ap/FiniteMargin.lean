import ProgressionTails
import Mathlib.Data.Nat.Sqrt

/-! The exact sample margin left after discarding moderate-prime failures. -/

namespace Erdos396SmoothAP

open Finset
open scoped Classical
open Erdos396ModeratePrimeTails (screenedPrimeTail screenedPrimes)

noncomputable def fixedGood (M w B T : ℕ) : Finset ℕ :=
  (range T).filter fun t =>
    ∀ p : ℕ, p.Prime → B < p → ∀ i < w,
      p ∣ endpoint M t-i → highDigit p (endpoint M t)

noncomputable def movingGood (M w B d T : ℕ) : Finset ℕ :=
  (range T).filter fun t =>
    ∀ p : ℕ, p.Prime → B < p → T < p^d → ∀ i < w,
      p ∣ endpoint M t-i → highDigit p (endpoint M t)

theorem moving_subset_fixed_union_tail {M w B d T : ℕ} (hd : 0 < d) :
    movingGood M w B d T ⊆ fixedGood M w B T ∪
      screenedPrimeTail T B d (primeFailures M w T) := by
  intro t ht
  obtain ⟨htRange, hMoving⟩ := mem_filter.mp ht
  by_cases hFixed : t ∈ fixedGood M w B T
  · exact mem_union_left _ hFixed
  · apply mem_union_right _
    have hBad : ¬ ∀ p : ℕ, p.Prime → B < p → ∀ i < w,
        p ∣ endpoint M t-i → highDigit p (endpoint M t) :=
      fun h => hFixed (mem_filter.mpr ⟨htRange, h⟩)
    push Not at hBad
    obtain ⟨p, hp, hpB, i, hi, hDiv, hNoDigit⟩ := hBad
    have hSmall : p^d ≤ T := by
      by_contra! hBig
      exact hNoDigit (hMoving p hp hpB hBig i hi hDiv)
    have hpT : p ≤ T := by
      have hPow : p≤p^d := by
        simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (show 1≤d by omega)
      exact hPow.trans hSmall
    have hpScreen : p ∈ screenedPrimes T B d :=
      mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hpB, hSmall⟩
    exact mem_biUnion.mpr ⟨p, hpScreen,
      mem_filter.mpr ⟨htRange, ⟨i, hi, hDiv⟩, hNoDigit⟩⟩

/-- A positive N/C margin on moving-cutoff candidates gives the full
finite budget once all three deterministic costs are below N/(4C). -/
theorem finite_margin_of_moving_gap {M w B d T C : ℕ}
    (hM : w < M) (hSmooth : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B)
    (hw : 0 < w) (hB : 2 ≤ B) (hBw : w ≤ B) (hd : 2 ≤ d) (hT : 2 ≤ T)
    (hCutoff : 4*C*w ≤ B) (hExponent : 832*C*w ≤ cutoffWeight d)
    (hScale : (4*C*w)^2*M ≤ T) (hAddend : 4*C*w ≤ T)
    (hMany : T < C*(movingGood M w B d T).card) :
    w*(T/B + Nat.sqrt (M*T) + 1) < (fixedGood M w B T).card := by
  let A := 4*C*w
  let F := screenedPrimeTail T B d (primeFailures M w T)
  have hF : cutoffWeight d*F.card ≤ 208*T*w := uniform_progression_tail hM hSmooth hB hBw hT hd
  have hErrScaled : (208*w)*(4*C*F.card) ≤ (208*w)*T := calc
    _ = (832*C*w)*F.card := by ring
    _ ≤ cutoffWeight d*F.card := Nat.mul_le_mul_right _ hExponent
    _ ≤ 208*T*w := hF
    _ = _ := by ring
  have hErr : 4*C*F.card ≤ T := Nat.le_of_mul_le_mul_left hErrScaled (by positivity)
  have hDivision : A*(T/B) ≤ T := calc
    _ ≤ B*(T/B) := Nat.mul_le_mul_right _ hCutoff
    _ ≤ T := Nat.mul_comm B (T/B) ▸ Nat.div_mul_le_self T B
  have hSquare : (A * Nat.sqrt (M*T))^2 ≤ T^2 := calc
    _ = A^2*(Nat.sqrt (M*T))^2 := Nat.mul_pow _ _ _
    _ ≤ A^2*(M*T) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
    _ = (A^2*M)*T := by ring
    _ ≤ T*T := Nat.mul_le_mul_right _ hScale
    _ = _ := (pow_two _).symm
  have hSqrt : A*Nat.sqrt (M*T) ≤ T :=
    le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _) hSquare
  have hBudget : 4*C*(w*(T/B + Nat.sqrt (M*T) + 1)) ≤ 3*T := calc
    _ = A*(T/B)+A*Nat.sqrt (M*T)+A := by dsimp [A]; ring
    _ ≤ T+T+T := Nat.add_le_add (Nat.add_le_add hDivision hSqrt) hAddend
    _ = _ := by ring
  have hCover : (movingGood M w B d T).card ≤ (fixedGood M w B T).card+F.card :=
    (card_le_card (moving_subset_fixed_union_tail (by omega : 0 < d))).trans (card_union_le _ _)
  have hCount := Nat.mul_le_mul_left (4*C) hCover
  rw [Nat.mul_add] at hCount
  have hStrict := Nat.mul_lt_mul_of_pos_left hMany (by decide : 0 < (4:ℕ))
  rw [← Nat.mul_assoc] at hStrict
  apply Nat.lt_of_mul_lt_mul_left (a := 4*C)
  omega

#print axioms moving_subset_fixed_union_tail
#print axioms finite_margin_of_moving_gap

end Erdos396SmoothAP
