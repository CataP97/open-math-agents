import Mathlib

/-! Encode each finite real alphabet and extend the decoder injectively. -/
namespace Erdos101FiniteAlphabet

open Finset

private noncomputable def alphabetTop (A : Finset ℝ) : ℝ := by
  classical
  exact if h : A.Nonempty then A.max' h else 0

private theorem alphabet_le_top {A : Finset ℝ} {a : ℝ} (ha : a ∈ A) :
    a ≤ alphabetTop A := by
  classical
  unfold alphabetTop
  rw [dif_pos ⟨a,ha⟩]
  exact Finset.le_max' _ _ ha

noncomputable def decodeAlphabet {B : ℕ} (A : Finset ℝ) (i : Fin B) : ℝ := by
  classical
  exact if h : i.val < A.card then (A.orderIsoOfFin rfl ⟨i.val,h⟩).val
    else alphabetTop A + 1 + (i.val : ℝ)

noncomputable def labelOf {B : ℕ} {A : Finset ℝ} (cap : A.card ≤ B) (x : A) : Fin B :=
  Fin.castLE cap ((A.orderIsoOfFin rfl).symm x)

theorem decode_label {B : ℕ} {A : Finset ℝ} (cap : A.card ≤ B) (x : A) :
    decodeAlphabet A (labelOf cap x) = x.val := by
  classical
  let index := (A.orderIsoOfFin rfl).symm x
  have entry : (labelOf cap x).val < A.card := index.isLt
  rw [decodeAlphabet, dif_pos entry]
  have eq : (⟨(labelOf cap x).val,entry⟩ : Fin A.card) = index := Fin.ext rfl
  rw [eq]
  exact congrArg Subtype.val ((A.orderIsoOfFin rfl).apply_symm_apply x)

theorem decode_injective {B : ℕ} (A : Finset ℝ) : Function.Injective (decodeAlphabet (B:=B) A) := by
  classical
  intro i j equality
  by_cases hi : i.val < A.card <;> by_cases hj : j.val < A.card
  · simp only [decodeAlphabet, dif_pos hi, dif_pos hj] at equality
    apply Fin.ext
    exact congrArg (fun k : Fin A.card => k.val)
      ((A.orderIsoOfFin rfl).injective (Subtype.ext equality))
  · simp only [decodeAlphabet,dif_pos hi,dif_neg hj] at equality
    have bound := alphabet_le_top (A.orderIsoOfFin rfl ⟨i.val,hi⟩).property
    have n : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    linarith only [bound,n,equality]
  · simp only [decodeAlphabet,dif_neg hi,dif_pos hj] at equality
    have bound := alphabet_le_top (A.orderIsoOfFin rfl ⟨j.val,hj⟩).property
    have n : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
    linarith only [bound,n,equality]
  · simp only [decodeAlphabet,dif_neg hi,dif_neg hj] at equality
    apply Fin.ext
    exact_mod_cast add_left_cancel equality

noncomputable def encodePoint {B d : ℕ} (S : Finset (Fin d → ℝ))
    (cap : ∀ i, (S.image (fun x => x i)).card ≤ B) (x : S) (i : Fin d) : Fin B :=
  labelOf (cap i) ⟨x.val i,Finset.mem_image_of_mem _ x.property⟩

theorem decode_encoded_point {B d : ℕ} (S : Finset (Fin d → ℝ))
    (cap : ∀ i, (S.image (fun x => x i)).card ≤ B) (x : S) (i : Fin d) :
    decodeAlphabet (S.image (fun p => p i)) (encodePoint S cap x i) = x.val i :=
  decode_label _ _

theorem encode_point_injective {B d : ℕ} (S : Finset (Fin d → ℝ))
    (cap : ∀ i, (S.image (fun x => x i)).card ≤ B) :
    Function.Injective (encodePoint S cap) := by
  intro x y eq
  apply Subtype.ext
  funext i
  have same := congrArg (decodeAlphabet (S.image (fun p => p i))) (congrFun eq i)
  simpa only [decode_encoded_point] using same

end Erdos101FiniteAlphabet

#print axioms Erdos101FiniteAlphabet.decode_injective
#print axioms Erdos101FiniteAlphabet.encode_point_injective
