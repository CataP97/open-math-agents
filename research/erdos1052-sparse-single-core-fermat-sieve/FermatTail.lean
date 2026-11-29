import FermatProgression

/-! Closed kernel checks of bounded Fermat progressions. -/

namespace Erdos1052FermatProgression

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_22_part_0 :
    scanBlock (scanPredicate 22) 12 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_22_part_1 :
    scanBlock (scanPredicate 22) 12 4096 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_22_part_2 :
    scanBlock (scanPredicate 22) 12 8192 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_22_part_3 :
    scanBlock (scanPredicate 22) 12 12288 = true := by
  decide +kernel

theorem scan_22 : scanBlock (scanPredicate 22) 14 0 = true := by
  change ((scanBlock (scanPredicate 22) 12 0 &&
      scanBlock (scanPredicate 22) 12 4096) &&
      (scanBlock (scanPredicate 22) 12 8192 &&
      scanBlock (scanPredicate 22) 12 12288)) = true
  simp only [scan_22_part_0, scan_22_part_1, scan_22_part_2, scan_22_part_3, Bool.and_self]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_23_part_0 :
    scanBlock (scanPredicate 23) 12 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_23_part_1 :
    scanBlock (scanPredicate 23) 12 4096 = true := by
  decide +kernel

theorem scan_23 : scanBlock (scanPredicate 23) 13 0 = true := by
  change (scanBlock (scanPredicate 23) 12 0 &&
      scanBlock (scanPredicate 23) 12 4096) = true
  simp only [scan_23_part_0, scan_23_part_1, Bool.and_self]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem scan_24 : scanBlock (scanPredicate 24) 12 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem scan_25 : scanBlock (scanPredicate 25) 11 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem scan_26 : scanBlock (scanPredicate 26) 10 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem scan_27 : scanBlock (scanPredicate 27) 9 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem scan_28 : scanBlock (scanPredicate 28) 8 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem scan_29 : scanBlock (scanPredicate 29) 7 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem scan_30 : scanBlock (scanPredicate 30) 6 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem scan_31 : scanBlock (scanPredicate 31) 5 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem scan_32 : scanBlock (scanPredicate 32) 4 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem scan_33 : scanBlock (scanPredicate 33) 3 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem scan_34 : scanBlock (scanPredicate 34) 2 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem scan_35 : scanBlock (scanPredicate 35) 1 0 = true := by
  decide +kernel

end Erdos1052FermatProgression

#print axioms Erdos1052FermatProgression.scan_22
#print axioms Erdos1052FermatProgression.scan_23
#print axioms Erdos1052FermatProgression.scan_24
#print axioms Erdos1052FermatProgression.scan_25
#print axioms Erdos1052FermatProgression.scan_26
#print axioms Erdos1052FermatProgression.scan_27
#print axioms Erdos1052FermatProgression.scan_28
#print axioms Erdos1052FermatProgression.scan_29
#print axioms Erdos1052FermatProgression.scan_30
#print axioms Erdos1052FermatProgression.scan_31
#print axioms Erdos1052FermatProgression.scan_32
#print axioms Erdos1052FermatProgression.scan_33
#print axioms Erdos1052FermatProgression.scan_34
#print axioms Erdos1052FermatProgression.scan_35
