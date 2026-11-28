import Mathlib

/-! Classify the multiples of four whose odd square residues all lie below half. -/

namespace Erdos396ScaledOddFactor

open Finset

private theorem odd_square_in_upper_half {M : ℕ} (hM : 26 ≤ M) :
    ∃ k, Odd k ∧ k^2 < M ∧ M ≤ 2*k^2 := by
  classical
  let R := (range M).filter (fun k => Odd k ∧ k^2 < M)
  have hOne : 1 ∈ R :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), by decide, by omega⟩
  let k := R.max' ⟨1, hOne⟩
  have hkMem : k ∈ R := max'_mem _ _
  obtain ⟨_, hkOdd, hkSmall⟩ := mem_filter.mp hkMem
  have hNext : M ≤ (k+2)^2 := by
    by_contra! hSmall
    have hLe : k+2 ≤ (k+2)^2 := by
      rw [pow_two]
      simpa only [mul_one] using Nat.mul_le_mul_left (k+2) (show 1 ≤ k+2 by omega)
    have hNextOdd : Odd (k+2) := by
      obtain ⟨r, hr⟩ := hkOdd
      exact ⟨r+1, by omega⟩
    have hMember : k+2 ∈ R :=
      mem_filter.mpr ⟨mem_range.mpr (hLe.trans_lt hSmall), hNextOdd, hSmall⟩
    have hMax := le_max' R (k+2) hMember
    change k+2 ≤ k at hMax
    omega
  refine ⟨k, hkOdd, hkSmall, ?_⟩
  by_contra! hLow
  have hkLe : k ≤ 3 := by
    by_contra! hLarge
    have hParity := Nat.odd_iff.mp hkOdd
    have hkFive : 5 ≤ k := by omega
    have hMul := Nat.mul_le_mul_right k hkFive
    nlinarith only [hMul, hkFive, hNext, hLow]
  have hBound : (k+2)^2 ≤ 25 := Nat.pow_le_pow_left (by omega : k+2 ≤ 5) 2
  omega

/-- These four scales are exactly the positive multiples of four for
which every odd square residue is in the lower half. -/
theorem odd_square_always_lower_iff {M : ℕ} (hPos : 0 < M) (hFour : 4 ∣ M) :
    (∀ k : ℕ, Odd k → 2*(k^2%M)<M) ↔ M=4 ∨ M=8 ∨ M=20 ∨ M=24 := by
  constructor
  · intro hLow
    have hSmall : M ≤ 25 := by
      by_contra! hLarge
      obtain ⟨k, hkOdd, hkSmall, hkUpper⟩ := odd_square_in_upper_half hLarge
      have hBelow := hLow k hkOdd
      rw [Nat.mod_eq_of_lt hkSmall] at hBelow
      omega
    obtain ⟨c, hc⟩ := hFour
    have hLo : 1 ≤ c := by omega
    have hHi : c ≤ 6 := by omega
    interval_cases c
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · have hAt := hLow 3 (by decide)
      rw [show M=12 by omega] at hAt
      norm_num at hAt
    · have hAt := hLow 3 (by decide)
      rw [show M=16 by omega] at hAt
      norm_num at hAt
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (by omega)))
  · rintro hScales k hk
    have hTwo : 2 ∣ M := by
      obtain ⟨c, hc⟩ := hFour
      exact ⟨2*c, by omega⟩
    have hOdd : (k%M)%2=1 := by
      rw [Nat.mod_mod_of_dvd _ hTwo]
      exact Nat.odd_iff.mp hk
    rw [Nat.pow_mod k]
    have hCheck {m : ℕ} (hm : 0 < m) (hParity : (k%m)%2=1)
        (hTable : ∀ r : Fin m, r.val%2=1 → 2 * (r.val ^ 2 % m) < m) :
        2 * ((k % m) ^ 2 % m) < m :=
      hTable ⟨k%m, Nat.mod_lt _ hm⟩ hParity
    rcases hScales with rfl | rfl | rfl | rfl <;>
      exact hCheck (by decide) hOdd (by decide +kernel)

#print axioms odd_square_always_lower_iff

end Erdos396ScaledOddFactor
