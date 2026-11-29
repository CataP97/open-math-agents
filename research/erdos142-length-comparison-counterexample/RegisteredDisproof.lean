import OMAReductions.R_Erdos142_erdos_142_variants_lower_R8
import ExtremalSize

/-! The counterexample to the exact H2 of the registered R8 reduction. -/

namespace Erdos142Length

theorem registered_H2_false : ¬ OMA.R_Erdos142_erdos_142_variants_lower_R8.H2 := by
  intro h
  have h43 := h 4 3 (by decide)
  change Set.IsAPOfLengthFree.maxCard 4 3 ≤ Set.IsAPOfLengthFree.maxCard 3 3 at h43
  rw [four_term_at_three, three_term_at_three] at h43
  omega

#print axioms registered_H2_false

end Erdos142Length
