import MaskBranches

/-! Two of the large odd-prime groups found in the sixth-shell probe. -/

namespace Erdos396PrefixInterval

open Finset

theorem width26_example_prefix {H : Finset ℕ} (within : H⊆range 12) (card : H.card≤5) :
    let n := 536838143-∑ j∈H, (2:ℕ)^j
    ¬ n.descFactorial 26 ∣ n.centralBinom :=
  prefix_interval_obstruction (p := 3) (w := 26) (bits := 12) (slack := 5)
    (endpoint := 536838143) (fuel := 19)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) within card

theorem width28_example_prefix {H : Finset ℕ} (within : H⊆range 17) (card : H.card≤4) :
    let n := 1610481663-∑ j∈H, (2:ℕ)^j
    ¬ n.descFactorial 28 ∣ n.centralBinom :=
  prefix_interval_obstruction (p := 3) (w := 28) (bits := 17) (slack := 4)
    (endpoint := 1610481663) (fuel := 21)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) within card

end Erdos396PrefixInterval

#print axioms Erdos396PrefixInterval.width26_example_prefix
#print axioms Erdos396PrefixInterval.width28_example_prefix
