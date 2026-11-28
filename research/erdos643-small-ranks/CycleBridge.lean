import ErdosProblems.Erdos765.Definitions
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! Identify the two finite-vertex presentations of the four-cycle. -/

namespace Erdos643SmallRanks

theorem erdos765_cycle_eq : Erdos765.C4 = SimpleGraph.cycleGraph 4 := by
  ext a b
  change (b = a + 1 ∨ a = b + 1) ↔ (a - b = 1 ∨ b - a = 1)
  fin_cases a <;> fin_cases b <;> decide

#print axioms erdos765_cycle_eq

end Erdos643SmallRanks
