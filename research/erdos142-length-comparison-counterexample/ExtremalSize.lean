import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Tactic

/-! Exact arithmetic-progression extremal sizes at and before the length threshold. -/

namespace Erdos142Length

local notation "r" => Set.IsAPOfLengthFree.maxCard

private theorem free_of_card_lt {A : Finset ℕ} {k : ℕ} (hcard : A.card < k) :
    (A : Set ℕ).IsAPOfLengthFree k := by
  intro P hP hAP
  have hl := Set.encard_le_encard hP
  have he : P.encard = (k : ℕ∞) := hAP.card
  rw [he, Set.encard_coe_eq_coe_finsetCard] at hl
  have hle : k ≤ A.card := by exact_mod_cast hl
  omega

private theorem interval_card (N : ℕ) : (Finset.Icc 1 N).card = N := by
  simp [Nat.card_Icc]

private theorem interval_ap (N : ℕ) :
    ((Finset.Icc 1 N : Finset ℕ) : Set ℕ).IsAPOfLength (N : ℕ∞) := by
  refine ⟨1, 1, ?_, ?_⟩
  · simp
  · ext x
    simp only [Finset.mem_coe, Finset.mem_Icc, Nat.nsmul_eq_mul, mul_one, Set.mem_ofPred_eq]
    constructor
    · intro hx
      refine ⟨x - 1, ?_, by omega⟩
      exact_mod_cast (show x - 1 < N by omega)
    · rintro ⟨a, ha, rfl⟩
      have ha' : a < N := by exact_mod_cast ha
      omega

theorem shorter_interval {k N : ℕ} (h : N < k) : r k N = N := by
  unfold Set.IsAPOfLengthFree.maxCard
  apply IsGreatest.csSup_eq
  refine ⟨⟨Finset.Icc 1 N, fun _ ha => ha, free_of_card_lt (by simpa [interval_card] using h),
      interval_card N⟩, ?_⟩
  rintro _ ⟨A, hA, _, rfl⟩
  exact (Finset.card_le_card hA).trans_eq (interval_card N)

theorem exact_length {k : ℕ} (hk : 2 ≤ k) : r k k = k - 1 := by
  unfold Set.IsAPOfLengthFree.maxCard
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨Finset.Icc 1 (k - 1), ?_, ?_, interval_card _⟩
    · intro a ha
      have h := Finset.mem_Icc.mp ha
      exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩
    · exact free_of_card_lt (by rw [interval_card]; omega)
  · rintro _ ⟨A, hA, hfree, rfl⟩
    by_contra! hbig
    have he : A = Finset.Icc 1 k := by
      apply Finset.eq_of_subset_of_card_le hA
      rw [interval_card]
      omega
    subst A
    have hnot := (interval_ap k).not_isAPOfLengthFree
      (by exact_mod_cast (show 1 < k by omega))
    exact hnot hfree

theorem strict_growth_at_length {k : ℕ} (hk : 2 ≤ k) : r k k < r (k + 1) k := by
  rw [exact_length hk, shorter_interval (Nat.lt_succ_self _)]
  omega

theorem three_term_at_three : r 3 3 = 2 := exact_length (by decide)
theorem four_term_at_three : r 4 3 = 3 := shorter_interval (by decide)

#print axioms shorter_interval
#print axioms exact_length
#print axioms strict_growth_at_length
#print axioms three_term_at_three
#print axioms four_term_at_three

end Erdos142Length
