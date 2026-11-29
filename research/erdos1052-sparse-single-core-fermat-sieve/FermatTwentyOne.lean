import FermatProgression

/-! Closed kernel checks of bounded Fermat progressions. -/

namespace Erdos1052FermatProgression

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_21_part_0 :
    scanBlock (scanPredicate 21) 12 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_21_part_1 :
    scanBlock (scanPredicate 21) 12 4096 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_21_part_2 :
    scanBlock (scanPredicate 21) 12 8192 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_21_part_3 :
    scanBlock (scanPredicate 21) 12 12288 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_21_part_4 :
    scanBlock (scanPredicate 21) 12 16384 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_21_part_5 :
    scanBlock (scanPredicate 21) 12 20480 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_21_part_6 :
    scanBlock (scanPredicate 21) 12 24576 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_21_part_7 :
    scanBlock (scanPredicate 21) 12 28672 = true := by
  decide +kernel

theorem scan_21 : scanBlock (scanPredicate 21) 15 0 = true := by
  change (((scanBlock (scanPredicate 21) 12 0 &&
      scanBlock (scanPredicate 21) 12 4096) &&
      (scanBlock (scanPredicate 21) 12 8192 &&
      scanBlock (scanPredicate 21) 12 12288)) &&
      ((scanBlock (scanPredicate 21) 12 16384 &&
      scanBlock (scanPredicate 21) 12 20480) &&
      (scanBlock (scanPredicate 21) 12 24576 &&
      scanBlock (scanPredicate 21) 12 28672))) = true
  simp only [scan_21_part_0, scan_21_part_1, scan_21_part_2, scan_21_part_3, scan_21_part_4, scan_21_part_5, scan_21_part_6, scan_21_part_7, Bool.and_self]

end Erdos1052FermatProgression

#print axioms Erdos1052FermatProgression.scan_21
