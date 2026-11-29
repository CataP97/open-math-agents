import Width24Base

/-! Kernel check for the 277 masks below one fixed prefix. -/

namespace Erdos396FirstShell

private def tape11_0 : List ℕ :=
  [3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 3, 2, 2, 2, 2, 3, 3, 5, 5, 2, 2, 5, 3,
   3, 3, 2, 2, 3, 3, 3, 3, 3, 2, 2, 5, 3, 3, 3, 3, 3, 2, 2, 5, 3, 3, 5, 5,
   5, 3, 2, 2, 3, 3, 3, 3, 5, 5, 5, 5, 2, 2, 3, 5, 3, 3, 3, 3, 3, 103, 5, 2,
   2, 3, 3, 3, 5, 3, 3, 3, 3, 3, 3, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]

private def tape11_1 : List ℕ :=
  [2, 2, 29, 3, 79, 3, 3, 3, 7, 3, 3, 3, 3, 5, 2, 2, 7, 3, 3, 3, 3, 3, 5, 3,
   3, 3, 3, 3, 3, 2, 2, 3, 5, 3, 3, 3, 3, 3, 3, 7, 3, 3, 3, 3, 3, 2, 2, 3,
   3, 5, 3, 3, 3, 3, 5, 3, 3, 3, 3, 3, 3, 3, 2, 2, 3, 3, 3, 5, 3, 3, 3, 3,
   5, 7, 29, 3, 3, 3, 3, 3, 2, 2, 3, 3, 3, 3, 7, 3, 3, 3, 3, 3, 3, 7, 3, 5]

private def tape11_2 : List ℕ :=
  [5, 7, 23, 2, 2, 11, 3, 3, 3, 3, 5, 5, 3, 5, 3, 73, 5, 3, 3, 23, 5, 5, 269, 2,
   2, 5, 3, 3, 5, 5, 3, 139, 3, 3, 11, 3, 3, 5, 3, 3, 3, 3, 3, 3, 2, 2, 3, 3,
   3, 3, 3, 5, 3, 11, 3, 3, 11, 3, 3, 3, 157, 3, 11, 11, 11, 3, 2, 2, 3, 3, 3, 3,
   3, 3, 3, 3, 3, 3, 3, 59, 3, 127, 3, 3, 3]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem width24_part_11 :
    checkMasks width24Test 23 2 41943039 = true := by
  apply width24_tape_sound (tape :=
    tape11_0 ++ tape11_1 ++ tape11_2)
  decide +kernel

end Erdos396FirstShell

#print axioms Erdos396FirstShell.width24_part_11
