import Width24Part00
import Width24Part01
import Width24Part02
import Width24Part03
import Width24Part04
import Width24Part05
import Width24Part06
import Width24Part07
import Width24Part08
import Width24Part09
import Width24Part10
import Width24Part11
import Width24Part12
import Width24Part13
import Width24Part14

/-! Join the prefix checks and transfer the lower bound to width 25. -/

namespace Erdos396FirstShell

private theorem width24_checked :
    checkMasks width24Test 26 4 67108863 = true :=
  (width24_combine (b := 25) (s := 3) (n := 67108863) (width24_combine (b := 24) (s := 3) (n := 67108863) (width24_combine (b := 23) (s := 3) (n := 67108863) (width24_combine (b := 22) (s := 3) (n := 67108863) (width24_combine (b := 21) (s := 3) (n := 67108863) (width24_combine (b := 20) (s := 3) (n := 67108863) (width24_combine (b := 19) (s := 3) (n := 67108863) (width24_combine (b := 18) (s := 3) (n := 67108863) (width24_combine (b := 17) (s := 3) (n := 67108863) (width24_combine (b := 16) (s := 3) (n := 67108863) (width24_combine (b := 15) (s := 3) (n := 67108863) width24_part_00 width24_part_01) width24_part_02) width24_part_03) width24_part_04) width24_part_05) width24_part_06) width24_part_07) width24_part_08) width24_part_09) (width24_combine (b := 23) (s := 2) (n := 50331647) width24_part_10 width24_part_11)) (width24_combine (b := 24) (s := 2) (n := 33554431) (width24_combine (b := 23) (s := 2) (n := 33554431) width24_part_12 width24_part_13) width24_part_14))

set_option maxHeartbeats 4000000 in
theorem fourth_shell_lower_bound_24 {n : ℕ} (h : n.descFactorial 24 ∣ n.centralBinom) :
    2^26 ≤ n := by
  have bits : demand 24 + 4 = 26 := by decide +kernel
  have fuel : demand 24 + 4 + 1 = 27 := by decide +kernel
  have endpoint : (2:ℕ)^(demand 24+4)-1 = 67108863 := by decide +kernel
  have test : (fun x => decide (fastBlocked width24Primes.toFinset (demand 24+4+1) 24 x))
      = width24Test := by
    exact (congrArg (fun f x => decide (fastBlocked width24Primes.toFinset f 24 x)) fuel).trans rfl
  have input :
      ((fun x => decide (fastBlocked width24Primes.toFinset (demand 24+4+1) 24 x)),
        demand 24+4, (2:ℕ)^(demand 24+4)-1) = (width24Test, 26, 67108863) :=
    Prod.ext test (Prod.ext bits endpoint)
  have checked :
      checkMasks (fun x => decide (fastBlocked width24Primes.toFinset (demand 24+4+1) 24 x))
        (demand 24+4) 4 (2^(demand 24+4)-1) = true :=
    (congrArg (fun t : (ℕ → Bool) × ℕ × ℕ => checkMasks t.1 t.2.1 4 t.2.2 = true)
      input).mpr width24_checked
  rw [← bits]
  exact bound_from_mask_slack (P := width24Primes.toFinset) (w := 24) (s := 4)
    (fun p hp => width24Primes_certified p (List.mem_toFinset.mp hp)) checked h

theorem fourth_shell_lower_bound_25 {n : ℕ} (h : n.descFactorial 25 ∣ n.centralBinom) :
    2^26 ≤ n :=
  transfer_same_binary_demand (w := 24) (W := 25) (s := 4)
    (by decide) (by decide +kernel) fourth_shell_lower_bound_24 h

end Erdos396FirstShell

#print axioms Erdos396FirstShell.fourth_shell_lower_bound_24
#print axioms Erdos396FirstShell.fourth_shell_lower_bound_25
