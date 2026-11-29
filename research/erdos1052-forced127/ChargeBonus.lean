import Mathlib.Tactic

/-! The residual row with numerator 34263 has only four ternary units
after the seed and one large root are charged. -/

namespace Erdos1052SingletonTerminals

private lemma indicator_sum (E : Finset ℕ) (r : ℕ) (x : ℚ) :
    (∑ i ∈ E, if i=r then x else 0) = if r ∈ E then x else 0 := by
  classical
  simp

lemma ternary_four_units (E : Finset ℕ) (w : ℕ → ℚ) (v : ℕ → ℕ)
    (budget : (∑ r ∈ E,v r) ≤ 4)
    (v53 : 53 ∈ E → 3 ≤ v 53) (v71 : 71 ∈ E → 2 ≤ v 71)
    (charge : ∀ r ∈ E, w r ≤ (v r : ℚ)/125 +
      (if r=53 then 41/10000 else 0)+(if r=71 then 1/200 else 0)) :
    ∑ r ∈ E,w r ≤ 37/1000 := by
  classical
  have incompatible : ¬ (53 ∈ E ∧ 71 ∈ E) := by
    rintro ⟨a,b⟩
    have hh : ({53,71}:Finset ℕ) ⊆ E := Finset.insert_subset a (Finset.singleton_subset_iff.mpr b)
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (f:=v) hh (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair (by decide : (53:ℕ)≠71)] at hs
    have a3 := v53 a
    have b2 := v71 b
    omega
  have allowance : ((if 53 ∈ E then 41/10000 else 0):ℚ)+(if 71 ∈ E then 1/200 else 0) ≤ 1/200 := by
    by_cases a : 53 ∈ E <;> by_cases b : 71 ∈ E
    · exact (incompatible ⟨a,b⟩).elim
    · norm_num [a,b]
    · norm_num [a,b]
    · norm_num [a,b]
  have fraction : ∑ r ∈ E,(v r:ℚ)/125 ≤ 4/125 := by
    rw [←Finset.sum_div]
    have cb : (∑ r ∈ E,(v r:ℚ)) ≤ 4 := by exact_mod_cast budget
    linarith
  have sum := Finset.sum_le_sum charge
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,indicator_sum,indicator_sum] at sum
  linarith

lemma row47_gap : (37/1000 : ℚ)+27/5000+1/1024+1/10000 <
    1-((2:ℚ)^15/34263)*(1+1/(2:ℚ)^40) := by norm_num

end Erdos1052SingletonTerminals

#print axioms Erdos1052SingletonTerminals.ternary_four_units
#print axioms Erdos1052SingletonTerminals.row47_gap
