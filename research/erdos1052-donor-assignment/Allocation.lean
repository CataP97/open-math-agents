import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.Floor.Div

/-! Split a prime-power demand among finitely many positive factors. -/

namespace Erdos1052DonorAssignment

open Finset

theorem sum_allocation {ι : Type*} {S : Finset ι} {cap : ι → ℕ} {k : ℕ} :
    k ≤ ∑ i ∈ S, cap i ↔
      ∃ a : ι → ℕ, (∑ i ∈ S, a i) = k ∧ ∀ i ∈ S, a i ≤ cap i := by
  classical
  constructor
  · induction S using Finset.induction_on generalizing k with
    | empty =>
      intro le
      simp only [Finset.sum_empty, Nat.le_zero] at le
      exact ⟨fun _ => 0, by simp [le], by simp⟩
    | @insert i S not_mem ih =>
      rw [Finset.sum_insert not_mem]
      intro le
      let first := min (cap i) k
      have remaining : k - first ≤ ∑ j ∈ S, cap j := by
        dsimp [first]
        omega
      obtain ⟨a, total, bound⟩ := ih remaining
      let b := Function.update a i first
      refine ⟨b, ?_, ?_⟩
      · have unchanged : (∑ j ∈ S, b j) = ∑ j ∈ S, a j := by
          apply Finset.sum_congr rfl
          intro j hj
          have ne : j ≠ i := fun h => not_mem (h ▸ hj)
          simp [b, ne]
        rw [Finset.sum_insert not_mem, unchanged, total]
        have hi : b i = first := by simp [b]
        rw [hi, Nat.add_sub_of_le (min_le_right _ _)]
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simp [b, first]
        · have ne : j ≠ i := fun h => not_mem (h ▸ hj)
          simp [b, ne, bound j hj]
  · rintro ⟨a, total, bound⟩
    rw [← total]
    exact Finset.sum_le_sum bound

theorem prime_power_allocation {ι : Type*} {S : Finset ι} {g : ι → ℕ} {p k : ℕ}
    (hp : p.Prime) (positive : ∀ i ∈ S, g i ≠ 0) :
    p^k ∣ ∏ i ∈ S, g i ↔
      ∃ a : ι → ℕ, (∑ i ∈ S, a i) = k ∧ ∀ i ∈ S, p^(a i) ∣ g i := by
  rw [hp.pow_dvd_iff_le_factorization (Finset.prod_ne_zero_iff.mpr positive),
    Nat.factorization_prod_apply positive, sum_allocation]
  apply exists_congr
  intro a
  simp only [and_congr_right_iff]
  intro _
  exact ⟨fun h i hi => (hp.pow_dvd_iff_le_factorization (positive i hi)).mpr (h i hi),
    fun h i hi => (hp.pow_dvd_iff_le_factorization (positive i hi)).mp (h i hi)⟩

theorem exists_ceiling_share {ι : Type*} {S : Finset ι} {g : ι → ℕ} {p k : ℕ}
    (hp : p.Prime) (positive : ∀ i ∈ S, g i ≠ 0) (demand : 0 < k)
    (divides : p^k ∣ ∏ i ∈ S, g i) :
    let D := S.filter (fun i => p ∣ g i)
    ∃ i ∈ D, p^(k ⌈/⌉ D.card) ∣ g i := by
  classical
  intro D
  have sum_bound := (hp.pow_dvd_iff_le_factorization
    (Finset.prod_ne_zero_iff.mpr positive)).mp divides
  rw [Nat.factorization_prod_apply positive] at sum_bound
  have filter_eq : (∑ i ∈ D, (g i).factorization p) = ∑ i ∈ S, (g i).factorization p := by
    rw [show D = S.filter (fun i => p ∣ g i) by rfl, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : p ∣ g i
    · simp [h]
    · rw [if_neg h, Nat.factorization_eq_zero_of_not_dvd h]
  rw [← filter_eq] at sum_bound
  have nonempty : D.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at sum_bound
    omega
  by_contra h
  push Not at h
  let share := k ⌈/⌉ D.card
  have below (i : ι) (hi : i ∈ D) : (g i).factorization p ≤ share - 1 := by
    have belongs : i ∈ S := (Finset.mem_filter.mp hi).1
    have nondvd : ¬ share ≤ (g i).factorization p :=
      fun le => h i hi ((hp.pow_dvd_iff_le_factorization (positive i belongs)).mpr le)
    omega
  have total : k ≤ D.card * (share - 1) :=
    sum_bound.trans (by simpa using Finset.sum_le_sum below)
  have contradiction : share ≤ share - 1 :=
    (ceilDiv_le_iff_le_smul (β := ℕ) nonempty.card_pos).mpr total
  have pos : 0 < share := by
    by_contra! hzero
    have bound := (ceilDiv_le_iff_le_smul (β := ℕ) nonempty.card_pos).mp hzero
    simp at bound
    omega
  omega

end Erdos1052DonorAssignment

#print axioms Erdos1052DonorAssignment.sum_allocation
#print axioms Erdos1052DonorAssignment.prime_power_allocation
#print axioms Erdos1052DonorAssignment.exists_ceiling_share
