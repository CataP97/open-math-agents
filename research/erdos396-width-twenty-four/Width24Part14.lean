import Width24Base

/-! Kernel check for the 301 masks below one fixed prefix. -/

namespace Erdos396FirstShell

private def tape14_0 : List ℕ :=
  [3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 3, 2, 2, 2, 2, 3, 3, 3, 3, 2, 2, 3, 3,
   3, 3, 2, 2, 3, 3, 3, 3, 3, 2, 2, 3, 3, 3, 3, 3, 3, 2, 2, 3, 3, 3, 3, 3,
   3, 3, 2, 2, 3, 3, 3, 7, 3, 3, 3, 3, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2,
   2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 3]

private def tape14_1 : List ℕ :=
  [2, 2, 7, 3, 5, 3, 5, 3, 5, 3, 97, 3, 3, 3, 2, 2, 3, 3, 3, 3, 7, 3, 3, 3,
   3, 3, 3, 3, 3, 2, 2, 3, 3, 47, 3, 3, 157, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 3,
   3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3,
   3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]

private def tape14_2 : List ℕ :=
  [3, 3, 3, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2,
   2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 3, 3,
   3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 3, 3, 3, 5, 2, 2, 3, 3, 3, 3,
   3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 5, 3, 3, 3, 3]

private def tape14_3 : List ℕ :=
  [3, 3, 3, 3, 3, 3, 53, 5, 3, 3, 3, 3, 3]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem width24_part_14 :
    checkMasks width24Test 24 2 16777215 = true := by
  apply width24_tape_sound (tape :=
    tape14_0 ++ tape14_1 ++ tape14_2 ++ tape14_3)
  decide +kernel

end Erdos396FirstShell

#print axioms Erdos396FirstShell.width24_part_14
