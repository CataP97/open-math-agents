import EntropyLaws

/-! Two different rows disagree in at least three coordinates. -/
namespace Erdos101FiniteAlphabet

open Finset Real Erdos101Entropy

theorem three_disagreements {E A : Type*} [DecidableEq A] (symbol : E → Fin 4 → A)
    (pair_inj : ∀ i j, i ≠ j → Function.Injective (fun e : E => (symbol e i, symbol e j)))
    {x y : E} (different : x ≠ y) :
    3 ≤ ((Finset.univ : Finset (Fin 4)).filter (fun i => symbol x i ≠ symbol y i)).card := by
  let agree := (Finset.univ : Finset (Fin 4)).filter (fun i => symbol x i = symbol y i)
  have at_most : agree.card ≤ 1 := by
    by_contra! large
    obtain ⟨i, hi, j, hj, ij⟩ := Finset.one_lt_card.mp large
    exact different (pair_inj i j ij
      (Prod.ext (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2))
  have partition := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 4))) (fun i => symbol x i = symbol y i)
  rw [Finset.card_univ, Fintype.card_fin] at partition
  have counted : agree.card + ((Finset.univ : Finset (Fin 4)).filter
      (fun i => symbol x i ≠ symbol y i)).card = 4 := partition
  omega

theorem sum_of_missing_mass {E A : Type*} [Fintype E] [DecidableEq A]
    (symbol : E → Fin 4 → A)
    (pair_inj : ∀ i j, i ≠ j → Function.Injective (fun e : E => (symbol e i, symbol e j)))
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) (total : ∑ e, p e = 1) (x : E) :
    3 * (1 - p x) ≤ ∑ i, (1 - push (fun e => symbol e i) p (symbol x i)) := by
  classical
  have mass (i : Fin 4) :
      1 - push (fun e => symbol e i) p (symbol x i) =
        ∑ e, if symbol e i ≠ symbol x i then p e else 0 := by
    unfold push
    rw [← total, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases same : symbol e i = symbol x i <;> simp [same]
  simp_rw [mass]
  rw [Finset.sum_comm]
  have each (e : E) :
      (if e ≠ x then 3 * p e else 0) ≤
        ∑ i, if symbol e i ≠ symbol x i then p e else 0 := by
    by_cases diff : e ≠ x
    · rw [if_pos diff, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have he : (3 : ℝ) ≤ (((Finset.univ : Finset (Fin 4)).filter
          (fun i => symbol e i ≠ symbol x i)).card : ℝ) := by
        exact_mod_cast three_disagreements symbol pair_inj diff
      exact mul_le_mul_of_nonneg_right he (hp e)
    · have same : e = x := not_ne_iff.mp diff
      subst e
      simp
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun e _ => each e)
  have erase_eq : (Finset.univ.filter (fun e => e ≠ x) : Finset E) = Finset.univ.erase x := by
    ext e
    simp
  rw [← Finset.sum_filter, erase_eq, ← Finset.mul_sum, erase_total p total x] at sum
  exact sum

theorem entropy_gap_near_atom {E A : Type*} [Fintype E] [Fintype A] [DecidableEq A]
    (symbol : E → Fin 4 → A)
    (pair_inj : ∀ i j, i ≠ j → Function.Injective (fun e : E => (symbol e i, symbol e j)))
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) (total : ∑ e, p e = 1) (x : E)
    (positive : 0 < 1 - p x) (small : 5 * (Fintype.card E : ℝ) ≤ -log (1 - p x)) :
    (5/2 : ℝ) * entropy p ≤ ∑ i, entropy (push (fun e => symbol e i) p) := by
  let u := 1 - p x
  let H (i : Fin 4) := entropy (push (fun e => symbol e i) p)
  have upper := entropy_upper_near_atom p x hp total positive
  have head : 0 ≤ -log u := neg_nonneg.mpr (Real.log_nonpos positive.le (by dsimp [u]; linarith [hp x]))
  have each (i : Fin 4) : (1 - push (fun e => symbol e i) p (symbol x i)) * (-log u) ≤ H i :=
    entropy_lower_from_mass _ _ (push_nonneg _ _ hp) ((push_total _ _).trans total)
      (sub_le_sub_left (push_at_least _ _ hp x) 1)
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  rw [← Finset.sum_mul] at sum
  have lower := (mul_le_mul_of_nonneg_right (sum_of_missing_mass symbol pair_inj p hp total x) head).trans sum
  have scale := mul_le_mul_of_nonneg_left small positive.le
  change entropy p ≤ u * (-log u + (Fintype.card E : ℝ)) at upper
  change 3*u*(-log u) ≤ ∑ i, H i at lower
  change u*(5*(Fintype.card E : ℝ)) ≤ u*(-log u) at scale
  change (5/2 : ℝ)*entropy p ≤ ∑ i, H i
  nlinarith only [upper, lower, scale]

end Erdos101FiniteAlphabet

#print axioms Erdos101FiniteAlphabet.three_disagreements
#print axioms Erdos101FiniteAlphabet.sum_of_missing_mass
#print axioms Erdos101FiniteAlphabet.entropy_gap_near_atom
