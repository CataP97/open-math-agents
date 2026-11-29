import ExactAudit
import Multiplier

/-! Refined reciprocal charges for the terminal primes relevant to the 47 row. -/

namespace Erdos1052SingletonTerminals

open Finset

theorem refined_caps (R E : Finset ℕ) (sub : E ⊆ R)
    (pr : ∀ r ∈ R,r.Prime ∧ 3 < r)
    (child : ∀ i ∈ R \ E,∃ r ∈ R,r ∣ i+1)
    (unique : ∀ r ∈ R,∀ i ∈ R,∀ j ∈ R,r ∣ i+1 → r ∣ j+1 → i=j) :
    ∃ w : ℕ→ℚ, (∑ r ∈ R,1/((r:ℚ)+1)) ≤ ∑ r ∈ E,w r ∧
      (∀ r ∈ E,w r ≤ 2/((r:ℚ)-1)) ∧
      w 53 ≤ 281/10000 ∧ w 71 ≤ 21/1000 ∧ w 107 ≤ 3/125 ∧
      w 191 ≤ 1/125 ∧ w 281 ≤ 27/5000 := by
  classical
  let special : Finset ℕ := {53,71,107,191,281}
  let m := fun r : ℕ => if r ∈ special then 4 else 2
  let c := fun r : ℕ => 1/((r:ℚ)+1)
  let v := fun r : ℕ => 2/((r:ℚ)-1)
  let w := fun r : ℕ => c r+2/((m r:ℚ)*r-2)
  have minimum (r : ℕ) : 2 ≤ m r := by simp only [m]; split_ifs <;> decide
  have local_cap {r : ℕ} (hr : r ∈ R) : c r ≤ w r ∧ w r ≤ v r := by
    have rr : (3:ℚ) < r := by exact_mod_cast (pr r hr).2
    have mm : (2:ℚ) ≤ m r := by exact_mod_cast minimum r
    have mult := mul_nonneg (sub_nonneg.mpr mm) (show (0:ℚ) ≤ r by positivity)
    have den : 0 < (m r:ℚ)*r-2 := by nlinarith
    have h1 : 1/((r:ℚ)+1) ≤ 1/((r:ℚ)-1) := by
      apply (div_le_div_iff₀ (by positivity) (by linarith)).mpr
      linarith
    have h2 : 2/((m r:ℚ)*r-2) ≤ 1/((r:ℚ)-1) := by
      apply (div_le_div_iff₀ den (by linarith)).mpr
      nlinarith
    dsimp only [w,c,v]
    exact ⟨le_add_of_nonneg_right (by positivity),(add_le_add h1 h2).trans_eq (by ring)⟩
  have step {r i : ℕ} (hr : r ∈ R) (hi : i ∈ R) (di : r ∣ i+1) :
      c r+v i ≤ w r := by
    have up : m r*r ≤ i+1 := by
      dsimp only [m]
      split_ifs with h
      · exact special_multiplier (pr r hr).1 (pr i hi).1 (pr r hr).2 (pr i hi).2 di h
      · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le (pr r hr).1 (by have := (pr r hr).2; omega)
          (pr i hi).1 (by have := (pr i hi).2; omega) di
    have rq : (3:ℚ) < r := by exact_mod_cast (pr r hr).2
    have iq : (3:ℚ) < i := by exact_mod_cast (pr i hi).2
    have mq : (2:ℚ) ≤ m r := by exact_mod_cast minimum r
    have grow : (m r:ℚ)*r ≤ i+1 := by exact_mod_cast up
    have mult := mul_nonneg (sub_nonneg.mpr mq) (show (0:ℚ) ≤ r by positivity)
    dsimp only [w,v]
    apply add_le_add_right
    apply (div_le_div_iff₀ (by linarith) (by nlinarith)).mpr
    linarith
  refine ⟨w,?_,fun r hr => (local_cap (sub hr)).2,?_,?_,?_,?_,?_⟩
  · apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1.transport R E sub c v w
    · intro r hr
      split_ifs <;> first | exact (local_cap hr).1 | exact (local_cap hr).1.trans (local_cap hr).2
    · exact child
    · exact unique
    · intro r hr i hi div
      split_ifs <;> first | exact step hr hi div | exact (step hr hi div).trans (local_cap hr).2
  all_goals norm_num [w,c,m,special]

end Erdos1052SingletonTerminals

#print axioms Erdos1052SingletonTerminals.refined_caps
