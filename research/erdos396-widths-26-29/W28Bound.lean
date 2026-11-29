import W28Part00
import W28Part01
import W28Part02
import W28Part03
import W28Part04
import W28Part05
import W28Part06
import W28Part07
import W28Part08
import W28Part09
import W28Part10
import W28Part11
import W28Part12
import W28Part13
import W28Part14
import W28Part15
import W28Part16

/-! Exclude all endpoints below 2^29 at widths 28 and 29. -/

namespace Erdos396FirstShell

private theorem w28_join_0 : checkMasks (prefixTest w28Primes 30 28) 17 4 536870911 = true :=
  join_prefix (test := (prefixTest w28Primes 30 28)) (bits := 16)
    (slack := 3) (endpoint := 536870911) w28_part_00 w28_part_01

private theorem w28_join_1 : checkMasks (prefixTest w28Primes 30 28) 18 4 536870911 = true :=
  join_prefix (test := (prefixTest w28Primes 30 28)) (bits := 17)
    (slack := 3) (endpoint := 536870911) w28_join_0 w28_part_02

private theorem w28_join_2 : checkMasks (prefixTest w28Primes 30 28) 19 4 536870911 = true :=
  join_prefix (test := (prefixTest w28Primes 30 28)) (bits := 18)
    (slack := 3) (endpoint := 536870911) w28_join_1 w28_part_03

private theorem w28_join_3 : checkMasks (prefixTest w28Primes 30 28) 20 4 536870911 = true :=
  join_prefix (test := (prefixTest w28Primes 30 28)) (bits := 19)
    (slack := 3) (endpoint := 536870911) w28_join_2 w28_part_04

private theorem w28_join_4 : checkMasks (prefixTest w28Primes 30 28) 21 4 536870911 = true :=
  join_prefix (test := (prefixTest w28Primes 30 28)) (bits := 20)
    (slack := 3) (endpoint := 536870911) w28_join_3 w28_part_05

private theorem w28_join_5 : checkMasks (prefixTest w28Primes 30 28) 22 4 536870911 = true :=
  join_prefix (test := (prefixTest w28Primes 30 28)) (bits := 21)
    (slack := 3) (endpoint := 536870911) w28_join_4 w28_part_06

private theorem w28_join_6 : checkMasks (prefixTest w28Primes 30 28) 23 4 536870911 = true :=
  join_prefix (test := (prefixTest w28Primes 30 28)) (bits := 22)
    (slack := 3) (endpoint := 536870911) w28_join_5 w28_part_07

private theorem w28_join_7 : checkMasks (prefixTest w28Primes 30 28) 24 4 536870911 = true :=
  join_prefix (test := (prefixTest w28Primes 30 28)) (bits := 23)
    (slack := 3) (endpoint := 536870911) w28_join_6 w28_part_08

private theorem w28_join_8 : checkMasks (prefixTest w28Primes 30 28) 25 4 536870911 = true :=
  join_prefix (test := (prefixTest w28Primes 30 28)) (bits := 24)
    (slack := 3) (endpoint := 536870911) w28_join_7 w28_part_09

private theorem w28_join_9 : checkMasks (prefixTest w28Primes 30 28) 26 4 536870911 = true :=
  join_prefix (test := (prefixTest w28Primes 30 28)) (bits := 25)
    (slack := 3) (endpoint := 536870911) w28_join_8 w28_part_10

private theorem w28_join_10 : checkMasks (prefixTest w28Primes 30 28) 27 4 536870911 = true :=
  join_prefix (test := (prefixTest w28Primes 30 28)) (bits := 26)
    (slack := 3) (endpoint := 536870911) w28_join_9 w28_part_11

private theorem w28_join_11 : checkMasks (prefixTest w28Primes 30 28) 27 3 402653183 = true :=
  join_prefix (test := (prefixTest w28Primes 30 28)) (bits := 26)
    (slack := 2) (endpoint := 402653183) w28_part_12 w28_part_13

private theorem w28_join_12 : checkMasks (prefixTest w28Primes 30 28) 28 4 536870911 = true :=
  join_prefix (test := (prefixTest w28Primes 30 28)) (bits := 27)
    (slack := 3) (endpoint := 536870911) w28_join_10 w28_join_11

private theorem w28_join_13 : checkMasks (prefixTest w28Primes 30 28) 27 3 268435455 = true :=
  join_prefix (test := (prefixTest w28Primes 30 28)) (bits := 26)
    (slack := 2) (endpoint := 268435455) w28_part_14 w28_part_15

private theorem w28_join_14 : checkMasks (prefixTest w28Primes 30 28) 28 3 268435455 = true :=
  join_prefix (test := (prefixTest w28Primes 30 28)) (bits := 27)
    (slack := 2) (endpoint := 268435455) w28_join_13 w28_part_16

private theorem w28_join_15 : checkMasks (prefixTest w28Primes 30 28) 29 4 536870911 = true :=
  join_prefix (test := (prefixTest w28Primes 30 28)) (bits := 28)
    (slack := 3) (endpoint := 536870911) w28_join_12 w28_join_14

theorem fourth_shell_width_28 {n : ℕ} (h : n.descFactorial 28 ∣ n.centralBinom) :
    2^29 ≤ n :=
  bound_from_verified_prefix (P := w28Primes) (w := 28) (slack := 4)
    (bits := 29) (fuel := 30) (endpoint := 536870911)
    w28_primes_certified (by decide +kernel) (by decide +kernel) (by decide +kernel) w28_join_15 h

theorem fourth_shell_width_29 {n : ℕ} (h : n.descFactorial 29 ∣ n.centralBinom) :
    2^29 ≤ n :=
  transfer_same_binary_demand (w := 28) (W := 29) (s := 4)
    (by decide) (by decide +kernel) fourth_shell_width_28 h

end Erdos396FirstShell

#print axioms Erdos396FirstShell.fourth_shell_width_28
#print axioms Erdos396FirstShell.fourth_shell_width_29
