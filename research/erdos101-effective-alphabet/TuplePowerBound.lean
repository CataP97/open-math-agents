import FiberTuples
import FiberBalance

/-! A dimension-independent power bound for oriented tuples. -/
namespace Erdos101FiniteAlphabet

open Finset Real Erdos101Tensor Erdos101Entropy

noncomputable def tupleExponent (r : ℝ) : ℝ := 4 * r⁻¹

noncomputable def tupleConstant (B : ℕ) (r : ℝ) : ℝ :=
  (((B ^ 4 : ℕ) : ℝ) + 1) / (tupleExponent r - 1)

theorem oriented_tuples_power_from_form (B : ℕ) {r : ℝ}
    (rlow : 2 < r) (rhigh : r ≤ 5/2)
    (localBound : ∀ R : Finset (Fin 4 → Fin B), RealizableRelation R →
      ∀ f : Fin 4 → Fin B → ℝ, (∀ i a, 0 ≤ f i a) →
        form (fun (x : R) i => x.1 i) f ≤ ∏ i, ell r (f i)) :
    1 < tupleExponent r ∧ tupleExponent r < 2 ∧ 0 < tupleConstant B r ∧
      ∀ (d : ℕ) (value : Fin d → Fin B → ℝ), (∀ j, Function.Injective (value j)) →
        ∀ S : Finset (Fin d → Fin B),
          ((orientedTuples value S).card : ℝ) ≤ tupleConstant B r * (S.card : ℝ) ^ tupleExponent r := by
  classical
  let s := r⁻¹
  have rp : 0 < r := by linarith
  have sp : 0 < s := inv_pos.mpr rp
  have slow : (1/3 : ℝ) ≤ s := by
    simpa only [one_div] using one_div_le_one_div_of_le rp (by linarith : r ≤ 3)
  have shigh : s < 1/2 := by
    simpa only [one_div] using one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 2) rlow
  have den : 0 < 4*s-1 := by linarith
  let K := (((B^4 : ℕ) : ℝ) + 1)/(4*s-1)
  have Kpos : 0 < K := div_pos (by positivity) den
  have lower : 1 < 4*s := by linarith
  have upper : 4*s < 2 := by linarith
  refine ⟨lower, upper, Kpos, ?_⟩
  intro d
  induction d with
  | zero =>
    intro value vi S
    have none : orientedTuples value S = ∅ := by ext q; simp [orientedTuples]
    rw [none, Finset.card_empty, Nat.cast_zero]
    positivity
  | succ d ih =>
    intro value vi S
    by_cases empty : S = ∅
    · subst S
      have none : orientedTuples value (∅ : Finset (Fin (d+1) → Fin B)) = ∅ := by
        ext q
        constructor
        · intro h
          exact False.elim ((Finset.notMem_empty _) ((Finset.mem_filter.mp h).2.1 0))
        · simp
      rw [none, Finset.card_empty, Nat.cast_zero]
      positivity
    let tailValue (j : Fin d) := value j.succ
    let weight (a : Fin B) : ℝ := (fiber S a).card
    have total : (∑ a, weight a) = (S.card : ℝ) := by
      dsimp only [weight]
      exact_mod_cast sum_fiber_card S
    have positive : 0 < ∑ a, weight a := by
      rw [total]
      exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
    have shape_mono {f : Fin 4 → Fin B} (fm : f ∈ shapes (value 0)) :
        StrictMono (fun i => value 0 (f i)) := (Finset.mem_filter.mp fm).2
    have shape_inj (f : Fin 4 → Fin B) (fm : f ∈ shapes (value 0)) : Function.Injective f := by
      intro i j eq
      exact (shape_mono fm).injective (congrArg (value 0) eq)
    have size : ((shapes (value 0)).card : ℝ) ≤ K * (4*s-1) := by
      calc
        _ ≤ ((B^4 : ℕ) : ℝ) := by exact_mod_cast shapes_card (value 0)
        _ ≤ ((B^4 : ℕ) : ℝ) + 1 := by linarith
        _ = _ := (div_mul_cancel₀ _ den.ne').symm
    have upper_cross (f : Fin 4 → Fin B) (fm : f ∈ shapes (value 0)) :
        ((fixedTuples tailValue (fun i => value 0 (f i)) (fun i => fiber S (f i))).card : ℝ)
          ≤ ∏ i, (weight (f i))^s := by
      have mono := shape_mono fm
      exact fixed_tuple_bound rp localBound tailValue (fun j => vi j.succ)
        (fun i => value 0 (f i)) mono.injective (mono (by decide : (0:Fin 4) < 1))
        (mono (by decide : (1:Fin 4) < 3)) (fun i => fiber S (f i))
    have split : ((orientedTuples value S).card : ℝ) ≤
        (∑ a : Fin B, ((orientedTuples tailValue (fiber S a)).card : ℝ)) +
        (∑ f ∈ shapes (value 0), ((fixedTuples tailValue (fun i => value 0 (f i))
          (fun i => fiber S (f i))).card : ℝ)) := by
      exact_mod_cast oriented_count_split value S
    have balance := fiber_balance weight (fun a => by positivity) positive
      (shapes (value 0)) shape_inj slow shigh.le Kpos.le size
    rw [total] at balance
    calc
      _ ≤ _ := split
      _ ≤ (∑ a, K * (weight a)^(4*s)) + (∑ f ∈ shapes (value 0), ∏ i, (weight (f i))^s) :=
        add_le_add (Finset.sum_le_sum (fun a _ => ih tailValue (fun j => vi j.succ) (fiber S a)))
          (Finset.sum_le_sum upper_cross)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact balance

theorem oriented_tuples_power (B : ℕ) :
    ∃ α K : ℝ, 1 < α ∧ α < 2 ∧ 0 < K ∧
      ∀ (d : ℕ) (value : Fin d → Fin B → ℝ), (∀ j, Function.Injective (value j)) →
        ∀ S : Finset (Fin d → Fin B), ((orientedTuples value S).card : ℝ) ≤ K * (S.card : ℝ)^α := by
  obtain ⟨r, low, high, bound⟩ := uniform_alphabet_form B
  exact ⟨tupleExponent r, tupleConstant B r, oriented_tuples_power_from_form B low high bound⟩

end Erdos101FiniteAlphabet

#print axioms Erdos101FiniteAlphabet.oriented_tuples_power

#print axioms Erdos101FiniteAlphabet.oriented_tuples_power_from_form
