import W26Part00
import W26Part01
import W26Part02
import W26Part03
import W26Part04
import W26Part05
import W26Part06
import W26Part07
import W26Part08
import W26Part09
import W26Part10
import W26Part11

/-! Exclude all endpoints below 2^27 at widths 26 and 27. -/

namespace Erdos396FirstShell

private theorem w26_join_0 : checkMasks (prefixTest w26Primes 28 26) 17 4 134217727 = true :=
  join_prefix (test := (prefixTest w26Primes 28 26)) (bits := 16)
    (slack := 3) (endpoint := 134217727) w26_part_00 w26_part_01

private theorem w26_join_1 : checkMasks (prefixTest w26Primes 28 26) 18 4 134217727 = true :=
  join_prefix (test := (prefixTest w26Primes 28 26)) (bits := 17)
    (slack := 3) (endpoint := 134217727) w26_join_0 w26_part_02

private theorem w26_join_2 : checkMasks (prefixTest w26Primes 28 26) 19 4 134217727 = true :=
  join_prefix (test := (prefixTest w26Primes 28 26)) (bits := 18)
    (slack := 3) (endpoint := 134217727) w26_join_1 w26_part_03

private theorem w26_join_3 : checkMasks (prefixTest w26Primes 28 26) 20 4 134217727 = true :=
  join_prefix (test := (prefixTest w26Primes 28 26)) (bits := 19)
    (slack := 3) (endpoint := 134217727) w26_join_2 w26_part_04

private theorem w26_join_4 : checkMasks (prefixTest w26Primes 28 26) 21 4 134217727 = true :=
  join_prefix (test := (prefixTest w26Primes 28 26)) (bits := 20)
    (slack := 3) (endpoint := 134217727) w26_join_3 w26_part_05

private theorem w26_join_5 : checkMasks (prefixTest w26Primes 28 26) 22 4 134217727 = true :=
  join_prefix (test := (prefixTest w26Primes 28 26)) (bits := 21)
    (slack := 3) (endpoint := 134217727) w26_join_4 w26_part_06

private theorem w26_join_6 : checkMasks (prefixTest w26Primes 28 26) 23 4 134217727 = true :=
  join_prefix (test := (prefixTest w26Primes 28 26)) (bits := 22)
    (slack := 3) (endpoint := 134217727) w26_join_5 w26_part_07

private theorem w26_join_7 : checkMasks (prefixTest w26Primes 28 26) 24 4 134217727 = true :=
  join_prefix (test := (prefixTest w26Primes 28 26)) (bits := 23)
    (slack := 3) (endpoint := 134217727) w26_join_6 w26_part_08

private theorem w26_join_8 : checkMasks (prefixTest w26Primes 28 26) 25 4 134217727 = true :=
  join_prefix (test := (prefixTest w26Primes 28 26)) (bits := 24)
    (slack := 3) (endpoint := 134217727) w26_join_7 w26_part_09

private theorem w26_join_9 : checkMasks (prefixTest w26Primes 28 26) 26 4 134217727 = true :=
  join_prefix (test := (prefixTest w26Primes 28 26)) (bits := 25)
    (slack := 3) (endpoint := 134217727) w26_join_8 w26_part_10

private theorem w26_join_10 : checkMasks (prefixTest w26Primes 28 26) 27 4 134217727 = true :=
  join_prefix (test := (prefixTest w26Primes 28 26)) (bits := 26)
    (slack := 3) (endpoint := 134217727) w26_join_9 w26_part_11

theorem fourth_shell_width_26 {n : ℕ} (h : n.descFactorial 26 ∣ n.centralBinom) :
    2^27 ≤ n :=
  bound_from_verified_prefix (P := w26Primes) (w := 26) (slack := 4)
    (bits := 27) (fuel := 28) (endpoint := 134217727)
    w26_primes_certified (by decide +kernel) (by decide +kernel) (by decide +kernel) w26_join_10 h

theorem fourth_shell_width_27 {n : ℕ} (h : n.descFactorial 27 ∣ n.centralBinom) :
    2^27 ≤ n :=
  transfer_same_binary_demand (w := 26) (W := 27) (s := 4)
    (by decide) (by decide +kernel) fourth_shell_width_26 h

end Erdos396FirstShell

#print axioms Erdos396FirstShell.fourth_shell_width_26
#print axioms Erdos396FirstShell.fourth_shell_width_27
