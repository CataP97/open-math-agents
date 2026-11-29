import ModularTower

/-! Exact modular successor certificates for three supplier exponents. -/

namespace Erdos1052ThirdPrimeSuccessors

open Finset

def seventeenSuccessors : Finset ℕ := {5,29,89,137,1361,11969,211889,2698649}
def largeSuccessors : Finset ℕ := {353,1553,2129,5441,6689,7793,72353,1286561}
def thirdSixSuccessors : Finset ℕ := {257,3329}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem seventeen_facts : ∀ p ∈ seventeenSuccessors,
    p.Prime ∧ p ≠ 2 ∧ p % 3 = 2 ∧ avoidsTower p ∧
      npowBinRec 25708463418 (17 : ZMod p) = -1 := by
  have primality : ∀ p ∈ seventeenSuccessors, p.Prime := by
    intro p hp
    simp only [seventeenSuccessors, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have tests : ∀ p ∈ seventeenSuccessors, p ≠ 2 ∧ p % 3 = 2 ∧ avoidsTower p ∧
      npowBinRec 25708463418 (17 : ZMod p) = -1 := by
    simp only [avoidsTower]
    decide +kernel
  exact fun p hp => ⟨primality p hp, tests p hp⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem large_facts : ∀ p ∈ largeSuccessors,
    p.Prime ∧ p ≠ 2 ∧ p % 3 = 2 ∧ avoidsTower p ∧
      npowBinRec 239945658568 (354689 : ZMod p) = -1 := by
  have primality : ∀ p ∈ largeSuccessors, p.Prime := by
    intro p hp
    simp only [largeSuccessors, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have tests : ∀ p ∈ largeSuccessors, p ≠ 2 ∧ p % 3 = 2 ∧ avoidsTower p ∧
      npowBinRec 239945658568 (354689 : ZMod p) = -1 := by
    simp only [avoidsTower]
    decide +kernel
  exact fun p hp => ⟨primality p hp, tests p hp⟩

set_option maxRecDepth 8192 in
theorem third_six_facts : ∀ p ∈ thirdSixSuccessors,
    p.Prime ∧ p ≠ 2 ∧ p % 3 = 2 ∧ avoidsTower p ∧ npowBinRec 64 (2879347902817 : ZMod p) = -1 := by
  have primality : ∀ p ∈ thirdSixSuccessors, p.Prime := by
    intro p hp
    simp only [thirdSixSuccessors, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  have tests : ∀ p ∈ thirdSixSuccessors, p ≠ 2 ∧ p % 3 = 2 ∧ avoidsTower p ∧ npowBinRec 64 (2879347902817 : ZMod p) = -1 := by
    simp only [avoidsTower]
    decide +kernel
  exact fun p hp => ⟨primality p hp, tests p hp⟩

end Erdos1052ThirdPrimeSuccessors

#print axioms Erdos1052ThirdPrimeSuccessors.seventeen_facts
#print axioms Erdos1052ThirdPrimeSuccessors.large_facts
#print axioms Erdos1052ThirdPrimeSuccessors.third_six_facts
