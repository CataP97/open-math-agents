import Width24Base

/-! Kernel check for the 277 masks below one fixed prefix. -/

namespace Erdos396FirstShell

private def tape13_0 : List ℕ :=
  [3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 5, 2, 2, 2, 2, 3, 5, 3, 3, 2, 2, 3, 3,
   3, 3, 2, 2, 5, 3, 3, 3, 11, 2, 2, 3, 3, 3, 3, 17, 17, 2, 2, 13, 3, 3, 3, 3,
   3, 3, 2, 2, 3, 3, 3, 3, 13, 13, 13, 3, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2,
   2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 3, 3, 3, 3, 3, 5, 3, 3, 3, 3, 3]

private def tape13_1 : List ℕ :=
  [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 127, 127, 2, 2, 101, 3, 3, 3, 3, 3, 5, 3,
   43, 127, 3, 3, 3, 2, 2, 3, 7, 3, 3, 127, 5, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 3,
   3, 5, 3, 3, 3, 3, 3, 373, 3, 7, 3, 5, 47, 3, 2, 2, 3, 3, 3, 5, 3, 3, 3, 3,
   3, 3, 3, 11, 3, 3, 3, 3, 2, 2, 3, 3, 3, 3, 13, 3, 157, 3, 3, 3, 3, 11, 5, 3]

private def tape13_2 : List ℕ :=
  [3, 3, 3, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2,
   2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 3, 3,
   3, 3, 3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 3, 3, 3, 3,
   3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem width24_part_13 :
    checkMasks width24Test 23 2 25165823 = true := by
  apply width24_tape_sound (tape :=
    tape13_0 ++ tape13_1 ++ tape13_2)
  decide +kernel

end Erdos396FirstShell

#print axioms Erdos396FirstShell.width24_part_13
