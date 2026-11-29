import JointEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Uniform elementary bounds for finite laws near a specified atom. -/
namespace Erdos101FiniteAlphabet

open Finset Real Erdos101Entropy
open private log_score from JointEntropy

theorem law_at_most_one {E : Type*} [Fintype E] (p : E → ℝ)
    (hp : ∀ e, 0 ≤ p e) (total : ∑ e, p e = 1) (e : E) : p e ≤ 1 :=
  (Finset.single_le_sum (fun f _ => hp f) (Finset.mem_univ e)).trans_eq total

theorem erase_total {E : Type*} [Fintype E] [DecidableEq E] (p : E → ℝ)
    (total : ∑ e, p e = 1) (e : E) :
    (∑ f ∈ (Finset.univ : Finset E).erase e, p f) = 1 - p e := by
  apply eq_sub_iff_add_eq.mpr
  exact (Finset.sum_erase_add Finset.univ p (Finset.mem_univ e)).trans total

theorem entropy_sum {E : Type*} [Fintype E] (p : E → ℝ) :
    entropy p = ∑ e, negMulLog (p e) := by
  simp [entropy, Finset.sum_neg_distrib, negMulLog_eq_neg]

theorem entropy_nonnegative {E : Type*} [Fintype E] (p : E → ℝ)
    (hp : ∀ e, 0 ≤ p e) (total : ∑ e, p e = 1) : 0 ≤ entropy p := by
  rw [entropy_sum]
  exact Finset.sum_nonneg fun e _ => negMulLog_nonneg (hp e) (law_at_most_one p hp total e)

private theorem negMulLog_le_complement {x : ℝ} (hx : 0 ≤ x) : negMulLog x ≤ 1 - x := by
  have bound := (log_score hx zero_le_one (fun _ => zero_lt_one)).1
  simpa [log_one, negMulLog_eq_neg, mul_neg] using bound

theorem entropy_le_card {E : Type*} [Fintype E] (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) :
    entropy p ≤ (Fintype.card E : ℝ) := by
  rw [entropy_sum]
  calc
    _ ≤ ∑ _ : E, (1 : ℝ) := Finset.sum_le_sum (fun e _ =>
      (negMulLog_le_complement (hp e)).trans (by linarith only [hp e]))
    _ = _ := by simp

theorem entropy_upper_near_atom {E : Type*} [Fintype E] (p : E → ℝ) (e : E)
    (hp : ∀ f, 0 ≤ p f) (total : ∑ f, p f = 1)
    (positive : 0 < 1 - p e) :
    entropy p ≤ (1 - p e) * (-log (1 - p e) + (Fintype.card E : ℝ)) := by
  classical
  let u := 1 - p e
  let tail := (Finset.univ : Finset E).erase e
  have mass : (∑ f ∈ tail, p f) = u := erase_total p total e
  have pos : 0 < u := positive
  have each (f : E) : negMulLog (p f) ≤ p f * (-log u) + u - p f := by
    have score := (log_score (hp f) pos.le (fun _ => pos)).1
    rw [mul_sub] at score
    rw [negMulLog_eq_neg]
    linarith
  have sum := Finset.sum_le_sum (s := tail) (fun f _ => each f)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_const, nsmul_eq_mul, mass] at sum
  have split : entropy p = (∑ f ∈ tail, negMulLog (p f)) + negMulLog (p e) := by
    rw [entropy_sum]
    exact (Finset.sum_erase_add Finset.univ (fun f => negMulLog (p f)) (Finset.mem_univ e)).symm
  have head : negMulLog (p e) ≤ u := negMulLog_le_complement (hp e)
  have card_limit : (tail.card : ℝ) ≤ (Fintype.card E : ℝ) := by
    exact_mod_cast card_le_univ tail
  have scale := mul_le_mul_of_nonneg_right card_limit pos.le
  change entropy p ≤ u * (-log u + (Fintype.card E : ℝ))
  nlinarith only [split, sum, head, scale]

theorem entropy_lower_from_mass {A : Type*} [Fintype A] (p : A → ℝ) (a : A) {u : ℝ}
    (hp : ∀ b, 0 ≤ p b) (total : ∑ b, p b = 1)
    (cap : 1 - p a ≤ u) :
    (1 - p a) * (-log u) ≤ entropy p := by
  classical
  let tail := (Finset.univ : Finset A).erase a
  have mass : (∑ b ∈ tail, p b) = 1 - p a := erase_total p total a
  have each (b : A) (hb : b ∈ tail) : p b * (-log u) ≤ negMulLog (p b) := by
    obtain zero | pos := (hp b).eq_or_lt
    · simp [← zero]
    have bound := (Finset.single_le_sum (fun j _ => hp j) hb).trans (mass.symm ▸ cap)
    have log_order := Real.log_le_log pos bound
    simp only [negMulLog_eq_neg, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_neg log_order) (hp b)
  have sum := Finset.sum_le_sum each
  rw [← Finset.sum_mul, mass] at sum
  apply sum.trans
  rw [entropy_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
    (fun b _ _ => negMulLog_nonneg (hp b) (law_at_most_one p hp total b))

end Erdos101FiniteAlphabet

#print axioms Erdos101FiniteAlphabet.entropy_upper_near_atom
#print axioms Erdos101FiniteAlphabet.entropy_lower_from_mass
#print axioms Erdos101FiniteAlphabet.entropy_le_card
