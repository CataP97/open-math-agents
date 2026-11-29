import IntervalTable
import PrunedBranches

/-! Recorded suffix tables checked by Lean for two sixth-shell intervals. -/

namespace Erdos396DigitInterval

open Finset Erdos396PrefixInterval

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private theorem trace26_19 :
    table 3 26 536799359 536800255 19 0 =
      #v[some (0), some (0), some (0), some (0), none, none, none, none, none, none, none, none, none, none, none, none] := by
  decide +kernel

private theorem trace26_18 :
    table 3 26 536799359 536800255 18 1 =
      #v[some (0), some (0), some (-1), some (-1), none, none, none, none, none, none, none, none, none, none, none, none] := by
  rw [table,trace26_19]
  decide +kernel

private theorem trace26_17 :
    table 3 26 536799359 536800255 17 2 =
      #v[some (0), some (0), some (-2), some (-2), none, none, none, none, none, none, none, none, none, none, none, none] := by
  rw [table,trace26_18]
  decide +kernel

private theorem trace26_16 :
    table 3 26 536799359 536800255 16 3 =
      #v[some (0), some (1), some (0), some (1), none, none, none, none, none, none, none, none, none, none, none, none] := by
  rw [table,trace26_17]
  decide +kernel

private theorem trace26_15 :
    table 3 26 536799359 536800255 15 4 =
      #v[some (0), some (0), some (-1), some (-1), none, none, none, none, none, none, none, none, none, none, none, none] := by
  rw [table,trace26_16]
  decide +kernel

private theorem trace26_14 :
    table 3 26 536799359 536800255 14 5 =
      #v[some (0), some (0), some (-2), some (-2), none, none, none, none, none, none, none, none, none, none, none, none] := by
  rw [table,trace26_15]
  decide +kernel

private theorem trace26_13 :
    table 3 26 536799359 536800255 13 6 =
      #v[some (0), some (1), some (0), some (1), none, none, none, none, none, none, none, none, none, none, none, none] := by
  rw [table,trace26_14]
  decide +kernel

private theorem trace26_12 :
    table 3 26 536799359 536800255 12 7 =
      #v[some (-1), some (-1), some (-1), some (-1), none, none, none, none, none, none, none, none, none, none, none, none] := by
  rw [table,trace26_13]
  decide +kernel

private theorem trace26_11 :
    table 3 26 536799359 536800255 11 8 =
      #v[some (-1), some (0), some (-1), some (0), none, none, none, none, none, none, none, none, none, none, none, none] := by
  rw [table,trace26_12]
  decide +kernel

private theorem trace26_10 :
    table 3 26 536799359 536800255 10 9 =
      #v[some (-1), some (1), some (-1), some (1), none, none, none, none, none, none, none, none, none, none, none, none] := by
  rw [table,trace26_11]
  decide +kernel

private theorem trace26_9 :
    table 3 26 536799359 536800255 9 10 =
      #v[some (-2), some (-2), some (-2), some (-2), none, none, none, none, none, none, none, none, none, none, none, none] := by
  rw [table,trace26_10]
  decide +kernel

private theorem trace26_8 :
    table 3 26 536799359 536800255 8 11 =
      #v[some (-2), some (-1), some (-2), some (-1), none, none, none, none, none, none, none, none, none, none, none, none] := by
  rw [table,trace26_9]
  decide +kernel

private theorem trace26_7 :
    table 3 26 536799359 536800255 7 12 =
      #v[some (-3), some (-3), some (-3), some (-3), none, none, none, none, none, none, none, none, none, none, none, none] := by
  rw [table,trace26_8]
  decide +kernel

private theorem trace26_6 :
    table 3 26 536799359 536800255 6 13 =
      #v[some (-3), some (-3), some (-4), some (-4), some (-3), some (-3), some (-4), some (-4), some (-3), some (-2), some (-3), some (-2), none, none, none, none] := by
  rw [table,trace26_7]
  decide +kernel

private theorem trace26_5 :
    table 3 26 536799359 536800255 5 14 =
      #v[some (-4), some (-4), some (-5), some (-5), some (-4), some (-4), some (-5), some (-5), some (-4), some (-4), some (-4), some (-4), some (-4), some (-4), some (-4), some (-4)] := by
  rw [table,trace26_6]
  decide +kernel

private theorem trace26_4 :
    table 3 26 536799359 536800255 4 15 =
      #v[some (-5), some (-5), some (-6), some (-6), some (-5), some (-5), some (-6), some (-6), some (-5), some (-5), some (-5), some (-5), some (-5), some (-5), some (-5), some (-5)] := by
  rw [table,trace26_5]
  decide +kernel

private theorem trace26_3 :
    table 3 26 536799359 536800255 3 16 =
      #v[some (-6), some (-6), some (-7), some (-7), some (-6), some (-6), some (-7), some (-7), some (-6), some (-6), some (-6), some (-6), some (-6), some (-6), some (-6), some (-6)] := by
  rw [table,trace26_4]
  decide +kernel

private theorem trace26_2 :
    table 3 26 536799359 536800255 2 17 =
      #v[some (-8), some (-7), some (-8), some (-7), some (-8), some (-7), some (-8), some (-7), some (-7), some (-6), some (-7), some (-7), some (-7), some (-6), some (-7), some (-7)] := by
  rw [table,trace26_3]
  decide +kernel

private theorem trace26_1 :
    table 3 26 536799359 536800255 1 18 =
      #v[some (-7), some (-5), some (-7), some (-5), some (-7), some (-5), some (-7), some (-5), some (-6), some (-5), some (-6), some (-5), some (-6), some (-5), some (-6), some (-5)] := by
  rw [table,trace26_2]
  decide +kernel

private theorem trace26_0 :
    table 3 26 536799359 536800255 0 19 =
      #v[some (1), some (3), some (1), some (3), some (1), some (3), some (1), some (3), some (1), some (3), some (1), some (3), some (1), some (3), some (1), some (3)] := by
  rw [table,trace26_1]
  decide +kernel

theorem width26_minimum :
    intervalMinimum 3 26 536799359 536800255 19 = some 1 := by
  rw [intervalMinimum,trace26_0]
  decide +kernel

theorem width26_attains :
    sumDeficit 3 26 536799527 20 = 1 := by decide +kernel

theorem width26_digit_prefix :
    MaskExcluded 26 10 3 536800255 := by
  intro H within count
  dsimp only
  apply digit_interval_obstruction (p:=3) (digits:=19) (lo:=536799359) (hi:=536800255)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    width26_minimum (by decide +kernel)
  · have h := Nat.sub_le_sub_left (removal_sum_le within count) 536800255
    have left : 536800255-removalCap 10 3 = 536799359 := by decide +kernel
    exact left ▸ h
  · exact Nat.sub_le _ _


private theorem trace28_12 :
    table 7 28 2144796559 2144796671 12 0 =
      #v[some (0), some (0), some (0), some (0), none, none, none, none, none, none, none, none, none, none, none, none] := by
  decide +kernel

private theorem trace28_11 :
    table 7 28 2144796559 2144796671 11 1 =
      #v[some (0), some (0), some (0), some (0), none, none, none, none, none, none, none, none, none, none, none, none] := by
  rw [table,trace28_12]
  decide +kernel

private theorem trace28_10 :
    table 7 28 2144796559 2144796671 10 2 =
      #v[some (0), some (1), some (0), some (1), none, none, none, none, none, none, none, none, none, none, none, none] := by
  rw [table,trace28_11]
  decide +kernel

private theorem trace28_9 :
    table 7 28 2144796559 2144796671 9 3 =
      #v[some (-1), some (-1), some (-1), some (-1), none, none, none, none, none, none, none, none, none, none, none, none] := by
  rw [table,trace28_10]
  decide +kernel

private theorem trace28_8 :
    table 7 28 2144796559 2144796671 8 4 =
      #v[some (-1), some (-1), some (-1), some (-1), none, none, none, none, none, none, none, none, none, none, none, none] := by
  rw [table,trace28_9]
  decide +kernel

private theorem trace28_7 :
    table 7 28 2144796559 2144796671 7 5 =
      #v[some (-1), some (0), some (-1), some (0), none, none, none, none, none, none, none, none, none, none, none, none] := by
  rw [table,trace28_8]
  decide +kernel

private theorem trace28_6 :
    table 7 28 2144796559 2144796671 6 6 =
      #v[some (-1), some (-1), some (-1), some (-1), none, none, none, none, none, none, none, none, none, none, none, none] := by
  rw [table,trace28_7]
  decide +kernel

private theorem trace28_5 :
    table 7 28 2144796559 2144796671 5 7 =
      #v[some (-1), some (-1), some (-2), some (-2), none, none, none, none, none, none, none, none, none, none, none, none] := by
  rw [table,trace28_6]
  decide +kernel

private theorem trace28_4 :
    table 7 28 2144796559 2144796671 4 8 =
      #v[some (-1), some (-1), some (-1), some (-1), none, none, none, none, none, none, none, none, none, none, none, none] := by
  rw [table,trace28_5]
  decide +kernel

private theorem trace28_3 :
    table 7 28 2144796559 2144796671 3 9 =
      #v[some (-1), some (0), some (-1), some (0), none, none, none, none, none, none, none, none, none, none, none, none] := by
  rw [table,trace28_4]
  decide +kernel

private theorem trace28_2 :
    table 7 28 2144796559 2144796671 2 10 =
      #v[some (-1), some (-1), some (-2), some (-2), some (-1), some (-1), some (-2), some (-2), some (-1), some (-1), some (-1), some (-1), some (-1), some (-1), some (-1), some (-1)] := by
  rw [table,trace28_3]
  decide +kernel

private theorem trace28_1 :
    table 7 28 2144796559 2144796671 1 11 =
      #v[some (-3), some (-2), some (-3), some (-2), some (-3), some (-2), some (-3), some (-2), some (-2), some (-2), some (-2), some (-2), some (-2), some (-2), some (-2), some (-2)] := by
  rw [table,trace28_2]
  decide +kernel

private theorem trace28_0 :
    table 7 28 2144796559 2144796671 0 12 =
      #v[some (1), some (1), some (0), some (0), some (1), some (1), some (0), some (0), some (1), some (1), some (1), some (1), some (1), some (1), some (1), some (1)] := by
  rw [table,trace28_1]
  decide +kernel

theorem width28_minimum :
    intervalMinimum 7 28 2144796559 2144796671 12 = some 1 := by
  rw [intervalMinimum,trace28_0]
  decide +kernel

theorem width28_attains :
    sumDeficit 7 28 2144796574 13 = 1 := by decide +kernel

theorem width28_digit_prefix :
    MaskExcluded 28 7 3 2144796671 := by
  intro H within count
  dsimp only
  apply digit_interval_obstruction (p:=7) (digits:=12) (lo:=2144796559) (hi:=2144796671)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    width28_minimum (by decide +kernel)
  · have h := Nat.sub_le_sub_left (removal_sum_le within count) 2144796671
    have left : 2144796671-removalCap 7 3 = 2144796559 := by decide +kernel
    exact left ▸ h
  · exact Nat.sub_le _ _

end Erdos396DigitInterval

#print axioms Erdos396DigitInterval.width26_minimum
#print axioms Erdos396DigitInterval.width26_attains
#print axioms Erdos396DigitInterval.width26_digit_prefix
#print axioms Erdos396DigitInterval.width28_minimum
#print axioms Erdos396DigitInterval.width28_attains
#print axioms Erdos396DigitInterval.width28_digit_prefix
