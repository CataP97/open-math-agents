import FermatProgression

/-! Closed kernel checks of bounded Fermat progressions. -/

namespace Erdos1052FermatProgression

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_20_part_0 :
    scanBlock (scanPredicate 20) 12 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_20_part_1 :
    scanBlock (scanPredicate 20) 12 4096 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_20_part_2 :
    scanBlock (scanPredicate 20) 12 8192 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_20_part_3 :
    scanBlock (scanPredicate 20) 12 12288 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_20_part_4 :
    scanBlock (scanPredicate 20) 12 16384 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_20_part_5 :
    scanBlock (scanPredicate 20) 12 20480 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_20_part_6 :
    scanBlock (scanPredicate 20) 12 24576 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_20_part_7 :
    scanBlock (scanPredicate 20) 12 28672 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_20_part_8 :
    scanBlock (scanPredicate 20) 12 32768 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_20_part_9 :
    scanBlock (scanPredicate 20) 12 36864 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_20_part_10 :
    scanBlock (scanPredicate 20) 12 40960 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_20_part_11 :
    scanBlock (scanPredicate 20) 12 45056 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_20_part_12 :
    scanBlock (scanPredicate 20) 12 49152 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_20_part_13 :
    scanBlock (scanPredicate 20) 12 53248 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_20_part_14 :
    scanBlock (scanPredicate 20) 12 57344 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_20_part_15 :
    scanBlock (scanPredicate 20) 12 61440 = true := by
  decide +kernel

theorem scan_20 : scanBlock (scanPredicate 20) 16 0 = true := by
  change ((((scanBlock (scanPredicate 20) 12 0 &&
      scanBlock (scanPredicate 20) 12 4096) &&
      (scanBlock (scanPredicate 20) 12 8192 &&
      scanBlock (scanPredicate 20) 12 12288)) &&
      ((scanBlock (scanPredicate 20) 12 16384 &&
      scanBlock (scanPredicate 20) 12 20480) &&
      (scanBlock (scanPredicate 20) 12 24576 &&
      scanBlock (scanPredicate 20) 12 28672))) &&
      (((scanBlock (scanPredicate 20) 12 32768 &&
      scanBlock (scanPredicate 20) 12 36864) &&
      (scanBlock (scanPredicate 20) 12 40960 &&
      scanBlock (scanPredicate 20) 12 45056)) &&
      ((scanBlock (scanPredicate 20) 12 49152 &&
      scanBlock (scanPredicate 20) 12 53248) &&
      (scanBlock (scanPredicate 20) 12 57344 &&
      scanBlock (scanPredicate 20) 12 61440)))) = true
  simp only [scan_20_part_0, scan_20_part_1, scan_20_part_2, scan_20_part_3, scan_20_part_4, scan_20_part_5, scan_20_part_6, scan_20_part_7, scan_20_part_8, scan_20_part_9, scan_20_part_10, scan_20_part_11, scan_20_part_12, scan_20_part_13, scan_20_part_14, scan_20_part_15, Bool.and_self]

end Erdos1052FermatProgression

#print axioms Erdos1052FermatProgression.scan_20
