import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Positivity

/-! Tensorization of a positive finite multilinear form. -/

namespace Erdos101Tensor

open scoped BigOperators

noncomputable def ell {A : Type*} [Fintype A] (r : ℝ) (f : A → ℝ) : ℝ :=
  (∑ a, (f a) ^ r) ^ r⁻¹

def form {I A E : Type*} [Fintype I] [Fintype E]
    (symbol : E → I → A) (f : I → A → ℝ) : ℝ :=
  ∑ e, ∏ i, f i (symbol e i)

def words {I A E : Type*} [Fintype I] [Fintype E]
    (symbol : E → I → A) (d : ℕ) (f : I → (Fin d → A) → ℝ) : ℝ :=
  ∑ w : Fin d → E, ∏ i, f i (fun j => symbol (w j) i)

private lemma split_sum {A : Type*} [Fintype A] {d : ℕ}
    (f : (Fin (d + 1) → A) → ℝ) :
    (∑ w, f w) = ∑ a : A, ∑ w : Fin d → A, f (Fin.cons a w) := by
  let e : (Fin (d + 1) → A) ≃ A × (Fin d → A) :=
    { toFun := fun w => (w 0, fun j => w j.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := by
        intro w
        funext j
        cases j using Fin.cases <;> simp
      right_inv := by intro p; ext <;> simp }
  calc
    (∑ w, f w) = ∑ p : A × (Fin d → A), f (Fin.cons p.1 p.2) :=
      Fintype.sum_equiv e _ _ (fun w => congrArg f (e.left_inv w).symm)
    _ = _ := Fintype.sum_prod_type _

private lemma nested_ell {A : Type*} [Fintype A] {d : ℕ} {r : ℝ} (hr : 0 < r)
    (f : (Fin (d + 1) → A) → ℝ) (hf : ∀ w, 0 ≤ f w) :
    ell r (fun a => ell r (fun w : Fin d → A => f (Fin.cons a w))) = ell r f := by
  have power (a : A) : (ell r (fun w : Fin d → A => f (Fin.cons a w))) ^ r =
      ∑ w : Fin d → A, (f (Fin.cons a w)) ^ r := by
    unfold ell
    exact Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (hf _) _) hr.ne'
  change ((∑ a, (ell r (fun w : Fin d → A => f (Fin.cons a w))) ^ r) ^ r⁻¹) = _
  rw [ell]
  congr 1
  simp_rw [power]
  exact (split_sum (fun w => (f w) ^ r)).symm

/-- A local inequality with constant one also holds at every product dimension. -/
theorem tensor {I A E : Type*} [Fintype I] [Fintype A] [Fintype E]
    (symbol : E → I → A) {r : ℝ} (hr : 0 < r)
    (localBound : ∀ g : I → A → ℝ, (∀ i a, 0 ≤ g i a) →
      form symbol g ≤ ∏ i, ell r (g i))
    (d : ℕ) (f : I → (Fin d → A) → ℝ) (nonneg : ∀ i w, 0 ≤ f i w) :
    words symbol d f ≤ ∏ i, ell r (f i) := by
  induction d with
  | zero =>
    let : Unique (Fin 0 → E) :=
      ⟨⟨Fin.elim0⟩, fun w => funext fun i => Fin.elim0 i⟩
    let : Unique (Fin 0 → A) :=
      ⟨⟨Fin.elim0⟩, fun w => funext fun i => Fin.elim0 i⟩
    have norm (i : I) : ell r (f i) = f i Fin.elim0 := by
      unfold ell
      rw [Fintype.sum_unique]
      exact Real.rpow_rpow_inv (nonneg i _) hr.ne'
    unfold words
    rw [Fintype.sum_unique]
    simp only [norm]
    apply le_of_eq
    refine Finset.prod_congr rfl fun i _ => congrArg (f i) ?_
    exact funext fun j => Fin.elim0 j
  | succ d ih =>
    let slice (i : I) (a : A) (w : Fin d → A) := f i (Fin.cons a w)
    let g (i : I) (a : A) := ell r (slice i a)
    have nonneg' (i : I) (a : A) : 0 ≤ g i a := by
      exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (nonneg i _) _) _
    have first : words symbol (d + 1) f ≤ form symbol g := by
      unfold words form
      rw [split_sum]
      apply Finset.sum_le_sum
      intro e _
      have matchSum :
          (∑ w : Fin d → E, ∏ i, f i (fun j => symbol ((Fin.cons e w : Fin (d + 1) → E) j) i)) =
            words symbol d (fun i => slice i (symbol e i)) := by
        unfold words
        apply Finset.sum_congr rfl
        intro w _
        refine Finset.prod_congr rfl fun i _ => congrArg (f i) ?_
        funext j
        cases j using Fin.cases <;> simp
      rw [matchSum]
      exact ih (fun i => slice i (symbol e i)) (fun i w => nonneg i _)
    calc
      words symbol (d + 1) f ≤ form symbol g := first
      _ ≤ ∏ i, ell r (g i) := localBound g nonneg'
      _ = ∏ i, ell r (f i) :=
        Finset.prod_congr rfl fun i _ => nested_ell hr (f i) (nonneg i)

theorem tensor_fintype {I A E J : Type*}
    [Fintype I] [Fintype A] [Fintype E] [Fintype J] [DecidableEq J]
    (symbol : E → I → A) {r : ℝ} (hr : 0 < r)
    (localBound : ∀ g : I → A → ℝ, (∀ i a, 0 ≤ g i a) →
      form symbol g ≤ ∏ i, ell r (g i))
    (f : I → (J → A) → ℝ) (nonneg : ∀ i w, 0 ≤ f i w) :
    (∑ w : J → E, ∏ i, f i (fun j => symbol (w j) i)) ≤ ∏ i, ell r (f i) := by
  let e := Fintype.equivFin J
  let ea := Equiv.arrowCongr e (Equiv.refl A)
  let ee := Equiv.arrowCongr e (Equiv.refl E)
  let g (i : I) (w : Fin (Fintype.card J) → A) := f i (ea.symm w)
  have same :
      (∑ w : J → E, ∏ i, f i (fun j => symbol (w j) i)) =
        words symbol (Fintype.card J) g := by
    unfold words
    refine Fintype.sum_equiv ee _ _ (fun w => Finset.prod_congr rfl fun i _ => ?_)
    apply congrArg (f i)
    funext j
    change symbol (w j) i = symbol (w (e.symm (e j))) i
    rw [e.symm_apply_apply]
  have sameEll (i : I) : ell r (g i) = ell r (f i) := by
    unfold ell
    congr 1
    exact ea.symm.sum_comp (fun a => (f i a) ^ r)
  calc
    _ = words symbol (Fintype.card J) g := same
    _ ≤ ∏ i, ell r (g i) := tensor symbol hr localBound _ g (fun i w => nonneg i _)
    _ = _ := Finset.prod_congr rfl fun i _ => sameEll i

end Erdos101Tensor

#print axioms Erdos101Tensor.tensor
#print axioms Erdos101Tensor.tensor_fintype
