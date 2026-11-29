import FermatTwenty
import FermatTwentyOne
import FermatTail
import SeedSplits
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.IntervalCases

/-! The unique mod-three-two candidate at high Fermat indices below the sparse-core bound. -/

namespace Erdos1052FermatProgression

theorem unique_high_candidate {v p : ℕ} (lo : 20 ≤ v) (prime : p.Prime)
    (cap : p < 2^38) (mod3 : p%3=2) (divides : p ∣ Nat.fermatNumber v) :
    v=23 ∧ p=167772161 := by
  obtain ⟨k, rfl, hi, hk⟩ := progression_range lo prime cap divides
  have passes : scanBlock (scanPredicate v) (36-v) 0 = true := by
    interval_cases v
    · exact scan_20
    · exact scan_21
    · exact scan_22
    · exact scan_23
    · exact scan_24
    · exact scan_25
    · exact scan_26
    · exact scan_27
    · exact scan_28
    · exact scan_29
    · exact scan_30
    · exact scan_31
    · exact scan_32
    · exact scan_33
    · exact scan_34
    · exact scan_35
  exact successful_point (scan_block_sound passes (Nat.zero_le _) (by simpa using hk))
    mod3 divides

private theorem binary_pow {m : ℕ} (x : ZMod m) (e : ℕ) : x^e = npowBinRec e x := by
  induction e with
  | zero => simp [npowBinRec_zero]
  | succ e ih => rw [pow_succ, npowBinRec_succ, ih]

set_option maxRecDepth 8192 in
theorem survivor_prime : Nat.Prime 167772161 := by
  apply lucas_primality _ 3
  · rw [binary_pow]
    decide +kernel
  · intro r hr hd
    rw [show (167772161:ℕ)-1 = 2^25*5 by decide, hr.dvd_mul] at hd
    have two_or_five : r=2 ∨ r=5 := hd.elim
      (fun d => Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow d)))
      (fun d => Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp d))
    rcases two_or_five with rfl | rfl <;> rw [binary_pow] <;> decide +kernel

set_option maxRecDepth 8192 in
theorem survivor_divides : 167772161 ∣ Nat.fermatNumber 23 :=
  fermat_dvd_from_mod (by decide +kernel)

theorem high_classification {v p : ℕ} (lo : 20 ≤ v) :
    (p.Prime ∧ p < 2^38 ∧ p%3=2 ∧ p ∣ Nat.fermatNumber v) ↔
      v=23 ∧ p=167772161 := by
  constructor
  · rintro ⟨prime, cap, mod3, divides⟩
    exact unique_high_candidate lo prime cap mod3 divides
  · rintro ⟨rfl,rfl⟩
    exact ⟨survivor_prime, by decide, by decide, survivor_divides⟩

end Erdos1052FermatProgression

#print axioms Erdos1052FermatProgression.unique_high_candidate
#print axioms Erdos1052FermatProgression.survivor_prime
#print axioms Erdos1052FermatProgression.survivor_divides
#print axioms Erdos1052FermatProgression.high_classification
