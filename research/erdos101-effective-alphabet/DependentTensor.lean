import TensorBound

/-! Tensorization with a potentially different row relation at each coordinate. -/
namespace Erdos101FiniteAlphabet

open Finset Real Erdos101Tensor
open private nested_ell from TensorBound

def dependentWords {I A : Type*} [Fintype I] {d : ℕ}
    (E : Fin d → Type*) [∀ j, Fintype (E j)]
    (symbol : ∀ j, E j → I → A) (f : I → (Fin d → A) → ℝ) : ℝ :=
  ∑ w : (∀ j, E j), ∏ i, f i (fun j => symbol j (w j) i)

private theorem split_dependent_sum {d : ℕ} (E : Fin (d+1) → Type*)
    [∀ j, Fintype (E j)] (f : (∀ j, E j) → ℝ) :
    (∑ w, f w) = ∑ e : E 0, ∑ w : (∀ j : Fin d, E j.succ), f (Fin.cons e w) := by
  let prepend := Fin.consEquiv E
  calc
    (∑ w, f w) = ∑ w : E 0 × (∀ j : Fin d, E j.succ), f (Fin.cons w.1 w.2) :=
      Fintype.sum_equiv prepend.symm _ _ (fun w => congrArg f (prepend.apply_symm_apply w).symm)
    _ = _ := Fintype.sum_prod_type _

theorem tensor_dependent {I A : Type*} [Fintype I] [Fintype A] {r : ℝ} (hr : 0 < r)
    (d : ℕ) (E : Fin d → Type*) [∀ j, Fintype (E j)]
    (symbol : ∀ j, E j → I → A)
    (localBound : ∀ j (g : I → A → ℝ), (∀ i a, 0 ≤ g i a) →
      form (symbol j) g ≤ ∏ i, ell r (g i))
    (f : I → (Fin d → A) → ℝ) (nonneg : ∀ i w, 0 ≤ f i w) :
    dependentWords E symbol f ≤ ∏ i, ell r (f i) := by
  induction d with
  | zero =>
    let empty : ∀ j : Fin 0, E j := fun j => Fin.elim0 j
    let : Unique (∀ j : Fin 0, E j) := ⟨⟨empty⟩,fun w => funext fun j => Fin.elim0 j⟩
    let : Unique (Fin 0 → A) := ⟨⟨Fin.elim0⟩,fun w => funext fun j => Fin.elim0 j⟩
    have norm (i : I) : ell r (f i) = f i Fin.elim0 := by
      unfold ell
      rw [Fintype.sum_unique]
      exact Real.rpow_rpow_inv (nonneg i _) hr.ne'
    unfold dependentWords
    rw [Fintype.sum_unique]
    simp only [norm]
    apply le_of_eq
    refine Finset.prod_congr rfl (fun i _ => congrArg (f i) ?_)
    exact funext fun j => Fin.elim0 j
  | succ d ih =>
    let tailType (j : Fin d) := E j.succ
    let : ∀ j : Fin d, Fintype (tailType j) := fun j => inferInstanceAs (Fintype (E j.succ))
    let tailSymbols (j : Fin d) := symbol j.succ
    let slice (i : I) (a : A) (w : Fin d → A) := f i (Fin.cons a w)
    let g (i : I) (a : A) := ell r (slice i a)
    have gn (i : I) (a : A) : 0 ≤ g i a :=
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (nonneg i _) _) _
    have first : dependentWords E symbol f ≤ form (symbol 0) g := by
      unfold dependentWords form
      rw [split_dependent_sum E]
      apply Finset.sum_le_sum
      intro e _
      have rows :
          (∑ w : (∀ j : Fin d, E j.succ), ∏ i,
            f i (fun j => symbol j ((Fin.cons e w) j) i)) =
            dependentWords tailType tailSymbols (fun i => slice i (symbol 0 e i)) := by
        unfold dependentWords
        apply Finset.sum_congr rfl
        intro w _
        refine Finset.prod_congr rfl (fun i _ => congrArg (f i) ?_)
        funext j
        cases j using Fin.cases <;> simp [tailSymbols]
      rw [rows]
      exact ih tailType tailSymbols (fun j => localBound j.succ)
        (fun i => slice i (symbol 0 e i)) (fun i w => nonneg i _)
    refine first.trans ((localBound 0 g gn).trans_eq ?_)
    apply Finset.prod_congr rfl
    intro i _
    exact nested_ell hr (f i) (nonneg i)

end Erdos101FiniteAlphabet

#print axioms Erdos101FiniteAlphabet.tensor_dependent
