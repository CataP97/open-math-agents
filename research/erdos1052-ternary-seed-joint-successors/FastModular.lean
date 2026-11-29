import Mathlib.Tactic
import Mathlib.Data.Nat.ModEq

/-! Modular powering with reduction after each binary digit. -/

namespace Erdos1052FastModular

/-- Binary modular exponentiation, with an early exit on a zero exponent. -/
def bitPowerMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1%v
  | f+1, b, e =>
      if e=0 then 1%v else (bitPowerMod v f b (e/2)^2*b^(e%2))%v

theorem bitPowerMod_eq (v : ℕ) :
    ∀ f b e : ℕ, e < 2^f → bitPowerMod v f b e = b^e%v
  | 0, b, e, h => by
    have ex : e=0 := by
      rw [pow_zero] at h
      omega
    rw [ex,pow_zero]
    rfl
  | f+1, b, e, h => by
    have bound : e/2 < 2^f := by
      rw [pow_succ] at h
      omega
    unfold bitPowerMod
    split_ifs with zero
    · simp [zero]
    · rw [bitPowerMod_eq v f b (e/2) bound]
      conv_rhs => rw [← Nat.div_add_mod e 2, pow_add, pow_mul']
      rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

/-- The byte-fuel interface used by the existing frontier certificates. -/
def powMod (v f b e : ℕ) : ℕ := bitPowerMod v (8*f) b e

theorem powMod_eq (v f b e : ℕ) (h : e < 256^f) : powMod v f b e = b^e%v := by
  apply bitPowerMod_eq
  simpa only [show (256:ℕ)=2^8 from by decide,←pow_mul] using h

end Erdos1052FastModular

#print axioms Erdos1052FastModular.powMod_eq
