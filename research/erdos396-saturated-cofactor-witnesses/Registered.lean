import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1
import Witnesses

/-! The exact registered cofactor step above the two certified widths. -/

namespace Erdos396Saturation

open OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1

theorem registered_shape : H2 ↔ ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, witness k n := Iff.rfl

theorem registered_iff_width_at_least_seven :
    H2 ↔ ∀ k : ℕ, 7 ≤ k → ∃ n : ℕ, witness k n := by
  rw [registered_shape]
  constructor
  · intro h k hk
    exact h k (by omega)
  · intro h k hk
    by_cases hh : 7 ≤ k
    · exact h k hh
    · interval_cases k
      · exact ⟨147949199, witness_5⟩
      · exact ⟨833298958799, witness_6⟩

#print axioms registered_shape
#print axioms registered_iff_width_at_least_seven

end Erdos396Saturation
