import LegendreObstruction

/-! A finite, kernel-produced certificate for the smallest binary shell. -/

namespace Erdos396FirstShell

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem basic_certificate :
    ∀ w : Fin 65, 19 ≤ w.val → ∀ n ∈ endpoints (demand w.val), blocked w.val n := by
  decide +kernel

theorem first_shell_empty_through_64 {w n : ℕ} (h19 : 19 ≤ w) (h64 : w ≤ 64)
    (h : n.descFactorial w ∣ n.centralBinom) :
    2 ^ (demand w + 1) ≤ n := by
  by_contra! small
  have hc := first_shell_candidate h small
  exact blocked_impossible (basic_certificate ⟨w, by omega⟩ h19 n hc) h

#print axioms Erdos396FirstShell.basic_certificate
#print axioms Erdos396FirstShell.first_shell_empty_through_64

end Erdos396FirstShell
