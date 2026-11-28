import Answer
import CycleBridge
import ErdosProblems.Erdos765
import PartIIH1
import PartIIH2

/-! The unconditional explicit asymptotics for Erdős #643(i). -/

namespace Erdos643SmallRanks

open Filter Asymptotics

theorem parts_i_explicit :
    ∀ t : ℕ, 1 ≤ t →
      (fun n : ℕ => (Erdos643.forcingThreshold n t : ℝ)) ~[atTop] forcingAsymptotic t := by
  apply parts_i_from_cycle_and_high_ranks
  · simpa only [erdos765_cycle_eq] using Erdos765.erdos_765
  · exact OMA.R_Erdos643_erdos_643_parts_ii_R1.main
      OMA.erdos643_part_ii_H1 OMA.erdos643_part_ii_H2

#print axioms parts_i_explicit

end Erdos643SmallRanks
