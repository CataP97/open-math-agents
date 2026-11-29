import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! A fixed repeated prime spends part of the multiplicative budget in the thin branch. -/
namespace Erdos1052RepeatedBudget

open Finset

def factor (q : ℕ) : ℚ := 1+5/(q:ℚ)

private theorem one_le_factor (q : ℕ) : 1≤factor q := by
  unfold factor
  exact le_add_of_nonneg_right (by positivity)

theorem budget_for_subset {S T : Finset ℕ} {B : ℕ}
    (seed : 65537∈S) (separate : 65537∉T) (included : T⊆S)
    (mass : ∏ q∈S, factor q ≤ 5001/5000)
    (small : ∀ q∈T, 0<q ∧ q≤B) :
    factor 65537 * (factor B)^T.card ≤ 5001/5000 := by
  have fits : insert 65537 T ⊆ S := insert_subset seed included
  have upper : ∏ q∈insert 65537 T, factor q ≤ ∏ q∈S, factor q := by
    apply prod_le_prod_of_subset_of_one_le fits
    · exact fun q _ => (by norm_num : (0:ℚ)≤1).trans (one_le_factor q)
    · exact fun q _ _ => one_le_factor q
  rw [prod_insert separate] at upper
  have lower : (factor B)^T.card ≤ ∏ q∈T, factor q := by
    rw [←prod_const]
    apply prod_le_prod
    · exact fun q _ => (by norm_num : (0:ℚ)≤1).trans (one_le_factor B)
    · intro q member
      obtain ⟨positive,cap⟩ := small q member
      unfold factor
      apply add_le_add (le_refl (1:ℚ))
      exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast positive)
        (by exact_mod_cast cap)
  have firstNonneg : 0≤factor 65537 := (by norm_num : (0:ℚ)≤1).trans (one_le_factor 65537)
  exact (mul_le_mul_of_nonneg_left lower firstNonneg).trans (upper.trans mass)

theorem card_lt_of_spent {S T : Finset ℕ} {B count : ℕ}
    (seed : 65537∈S) (separate : 65537∉T) (included : T⊆S)
    (mass : ∏ q∈S, factor q ≤ 5001/5000)
    (small : ∀ q∈T, 0<q ∧ q≤B)
    (cost : (5001/5000 : ℚ) < factor 65537*(factor B)^count) :
    T.card<count := by
  by_contra! large
  have raised := pow_le_pow_right₀ (one_le_factor B) large
  have monotone := mul_le_mul_of_nonneg_left raised ((by norm_num : (0:ℚ)≤1).trans (one_le_factor 65537))
  exact (not_le_of_gt cost) (monotone.trans (budget_for_subset seed separate included mass small))

theorem repeated_floor_with_seed {S : Finset ℕ} {p : ℕ}
    (seed : 65537∈S) (present : p∈S) (distinct : p≠65537) (positive : 0<p)
    (mass : ∏ q∈S, factor q ≤ 5001/5000) :
    40422≤p := by
  by_contra! short
  have small : ∀ q∈({p} : Finset ℕ), 0<q ∧ q≤40421 := by
    intro q member
    obtain rfl := mem_singleton.mp member
    exact ⟨positive,by omega⟩
  have impossible := card_lt_of_spent (B:=40421) (count:=1) seed (by simpa using distinct.symm)
    (singleton_subset_iff.mpr present) mass small (by norm_num [factor])
  simp at impossible

private theorem card_filter_lt_of_spent {S : Finset ℕ} {B count : ℕ} (seed : 65537∈S)
    (positive : ∀ q∈S, 0<q) (mass : ∏ q∈S, factor q ≤ 5001/5000)
    (cost : (5001/5000 : ℚ) < factor 65537*(factor B)^count) :
    ((S.erase 65537).filter (fun q => q≤B)).card<count := by
  let T := (S.erase 65537).filter (fun q => q≤B)
  have sub : T⊆S := (filter_subset _ _).trans (erase_subset _ _)
  have separate : 65537∉T := by simp [T]
  exact card_lt_of_spent seed separate sub mass
    (fun q h => ⟨positive q (sub h),(mem_filter.mp h).2⟩) cost

theorem at_most_one_through_80844 {S : Finset ℕ} (seed : 65537∈S)
    (positive : ∀ q∈S, 0<q) (mass : ∏ q∈S, factor q ≤ 5001/5000) :
    ((S.erase 65537).filter (fun q => q≤80844)).card≤1 :=
  Nat.le_of_lt_succ (card_filter_lt_of_spent seed positive mass (by norm_num [factor]))

theorem at_most_two_through_121268 {S : Finset ℕ} (seed : 65537∈S)
    (positive : ∀ q∈S, 0<q) (mass : ∏ q∈S, factor q ≤ 5001/5000) :
    ((S.erase 65537).filter (fun q => q≤121268)).card≤2 :=
  Nat.le_of_lt_succ (card_filter_lt_of_spent seed positive mass (by norm_num [factor]))

end Erdos1052RepeatedBudget

#print axioms Erdos1052RepeatedBudget.budget_for_subset
#print axioms Erdos1052RepeatedBudget.card_lt_of_spent
#print axioms Erdos1052RepeatedBudget.repeated_floor_with_seed
#print axioms Erdos1052RepeatedBudget.at_most_one_through_80844
#print axioms Erdos1052RepeatedBudget.at_most_two_through_121268
