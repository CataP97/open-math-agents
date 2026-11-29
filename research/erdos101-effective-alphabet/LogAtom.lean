import NearAtom

/-! The edge of the probability simplex has a margin at a polynomial mass scale. -/

namespace Erdos101FiniteAlphabet

open Finset Real Erdos101Entropy
open private log_score from JointEntropy
open private negMulLog_le_complement from EntropyLaws

theorem entropy_upper_near_atom_log {E : Type*} [Fintype E] (p : E → ℝ) (e : E)
    (hp : ∀ f, 0 ≤ p f) (total : ∑ f, p f = 1)
    {M : ℝ} (m1 : 1 ≤ M) (hM : (Fintype.card E : ℝ) ≤ M) (pos : 0 < 1 - p e) :
    entropy p ≤ (1 - p e) * (-log (1 - p e) + (1 + log M)) := by
  classical
  let u := 1 - p e
  let tail := (univ : Finset E).erase e
  let reference := u / M
  have Mp : 0 < M := zero_lt_one.trans_le m1
  have rp : 0 < reference := div_pos pos Mp
  have mass : (∑ f ∈ tail, p f) = u := erase_total p total e
  have each (f : E) : negMulLog (p f) ≤ p f * (-log reference) + reference - p f := by
    have score := (log_score (hp f) rp.le (fun _ => rp)).1
    rw [mul_sub] at score
    rw [negMulLog_eq_neg]
    linarith only [score]
  have sum := sum_le_sum (s := tail) (fun f _ => each f)
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul, mass] at sum
  have split : entropy p = (∑ f ∈ tail, negMulLog (p f)) + negMulLog (p e) := by
    rw [entropy_sum]
    exact (sum_erase_add univ (fun f => negMulLog (p f)) (mem_univ e)).symm
  have head : negMulLog (p e) ≤ u := negMulLog_le_complement (hp e)
  have card_limit : (tail.card : ℝ) ≤ (Fintype.card E : ℝ) := by
    exact_mod_cast card_le_univ tail
  have scale : (tail.card : ℝ) * reference ≤ u :=
    (mul_le_mul_of_nonneg_right (card_limit.trans hM) rp.le).trans_eq (by
      dsimp [reference]
      rw [mul_div_cancel₀ u Mp.ne'])
  have logref : log reference = log u - log M := log_div pos.ne' Mp.ne'
  rw [logref] at sum
  change entropy p ≤ u * (-log u + (1 + log M))
  nlinarith only [split, sum, head, scale]

theorem entropy_gap_near_atom_log {E A : Type*} [Fintype E] [Fintype A] [DecidableEq A]
    (symbol : E → Fin 4 → A)
    (pair_inj : ∀ i j, i ≠ j → Function.Injective (fun e : E => (symbol e i, symbol e j)))
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) (total : ∑ e, p e = 1) (x : E)
    {M : ℝ} (m1 : 1 ≤ M) (hM : (Fintype.card E : ℝ) ≤ M)
    (positive : 0 < 1 - p x) (small : 5 * (1 + log M) ≤ -log (1 - p x)) :
    (5/2 : ℝ) * entropy p ≤ ∑ i, entropy (push (fun e => symbol e i) p) := by
  let u := 1 - p x
  let H (i : Fin 4) := entropy (push (fun e => symbol e i) p)
  have upper := entropy_upper_near_atom_log p x hp total m1 hM positive
  have head : 0 ≤ -log u := neg_nonneg.mpr (Real.log_nonpos positive.le (by dsimp [u]; linarith [hp x]))
  have each (i : Fin 4) : (1 - push (fun e => symbol e i) p (symbol x i)) * (-log u) ≤ H i :=
    entropy_lower_from_mass _ _ (push_nonneg _ _ hp) ((push_total _ _).trans total)
      (sub_le_sub_left (push_at_least _ _ hp x) 1)
  have sum := sum_le_sum (s := univ) (fun i _ => each i)
  rw [← sum_mul] at sum
  have lower := (mul_le_mul_of_nonneg_right (sum_of_missing_mass symbol pair_inj p hp total x) head).trans sum
  have scale := mul_le_mul_of_nonneg_left small positive.le
  change entropy p ≤ u * (-log u + (1 + log M)) at upper
  change 3*u*(-log u) ≤ ∑ i, H i at lower
  change u*(5*(1+log M)) ≤ u*(-log u) at scale
  change (5/2 : ℝ)*entropy p ≤ ∑ i, H i
  nlinarith only [upper, lower, scale]

#print axioms Erdos101FiniteAlphabet.entropy_upper_near_atom_log
#print axioms Erdos101FiniteAlphabet.entropy_gap_near_atom_log

end Erdos101FiniteAlphabet
