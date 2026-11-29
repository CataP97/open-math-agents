import TensorBound
import ParametrizedLines

/-! Transfer the multilinear estimate to finite sets of marked affine lines. -/

namespace Erdos101FourAlphabet

open scoped BigOperators Classical
open Erdos101Tensor

abbrev Pattern := {f : Fin 4 → Fin 4 // WordValid f}

noncomputable instance : Fintype Pattern := Fintype.ofFinite _

def symbol (e : Pattern) (i : Fin 4) : Fin 4 := e.1 i

def LocalBound (r : ℝ) : Prop :=
  ∀ f : Fin 4 → Fin 4 → ℝ, (∀ i a, 0 ≤ f i a) →
    form symbol f ≤ ∏ i, ell r (f i)

theorem word_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℝ} (hr : 0 < r) (h : LocalBound r)
    (S : Finset (ι → Fin 4)) (T : Finset (Fin 4 → ι → Fin 4))
    (valid : ∀ w∈T, ∀ i, WordValid (fun j => w j i))
    (mem : ∀ w∈T, ∀ j, w j∈S) :
    (T.card : ℝ) ≤ (S.card : ℝ) ^ (4/r) := by
  classical
  let label (w : {w // w∈T}) (i : ι) : Pattern :=
    ⟨fun j => w.val j i, valid w.val w.property i⟩
  let V := T.attach.image label
  have injective : Function.Injective label := by
    intro x y eq
    apply Subtype.ext
    funext i j
    exact congrArg (fun p : ι → Pattern => symbol (p j) i) eq
  have card : V.card = T.card := by rw [Finset.card_image_of_injective _ injective, Finset.card_attach]
  let f (_ : Fin 4) (w : ι → Fin 4) : ℝ := if w∈S then 1 else 0
  have nonneg (i : Fin 4) (w : ι → Fin 4) : 0 ≤ f i w := by
    unfold f
    split <;> norm_num
  let weight (w : ι → Pattern) := ∏ i, f i (fun j => symbol (w j) i)
  have one (w : ι → Pattern) (hw : w∈V) : weight w = 1 := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hw
    unfold weight
    refine Finset.prod_eq_one fun i _ => ?_
    change (if x.val i ∈ S then (1 : ℝ) else 0) = 1
    rw [if_pos (mem x.val x.property i)]
  have lower : (T.card : ℝ) ≤ ∑ w, weight w := by
    calc
      (T.card : ℝ) = ∑ w ∈ V, weight w := by
        simp [Finset.sum_congr rfl one, card]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun w _ _ =>
        Finset.prod_nonneg fun i _ => nonneg i _
  have norm (i : Fin 4) : ell r (f i) = (S.card : ℝ) ^ r⁻¹ := by
    unfold ell
    congr 1
    have point (w : ι → Fin 4) : (f i w) ^ r = if w∈S then (1 : ℝ) else 0 := by
      unfold f
      split <;> simp [Real.zero_rpow hr.ne']
    simp_rw [point]
    rw [← Finset.sum_filter]
    simp
  have upper := tensor_fintype symbol hr h f nonneg
  change (∑ w, weight w) ≤ _ at upper
  apply lower.trans
  calc
    _ ≤ ∏ i, ell r (f i) := upper
    _ = (S.card : ℝ) ^ (4/r) := by
      simp only [norm, Fin.prod_const]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1
      push_cast
      rw [div_eq_mul_inv, mul_comm]

/-- Count both orientations and include the all-constant word at every mark. -/
theorem indexed_orientations_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℝ} (hr : 0 < r) (h : LocalBound r)
    (S : Finset (ι → Fin 4)) (T : Finset (Fin 4 → ι → Fin 4))
    (code : (ι → Fin 4) → ℕ)
    (valid : ∀ w∈T, ∀ i, WordValid (fun j => w j i))
    (ord : ∀ w∈T, code (w 0) < code (w 3))
    (mem : ∀ w∈T, ∀ j, w j∈S) :
    (S.card : ℝ) + 2*(T.card : ℝ) ≤ (S.card : ℝ) ^ (4/r) := by
  classical
  obtain ⟨U, card, good, active, inside⟩ := two_orientations S T code valid ord mem
  let constant (x : ι → Fin 4) (_ : Fin 4) := x
  let D := S.image constant
  have dcard : D.card = S.card := Finset.card_image_of_injective S
    (fun _ _ eq => congrFun eq (0 : Fin 4))
  have separate : Disjoint D U := by
    refine Finset.disjoint_left.mpr fun w wd wu => ?_
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp wd
    exact active _ wu rfl
  have fullCard : (D ∪ U).card = S.card + 2*T.card := by
    rw [Finset.card_union_of_disjoint separate, dcard, card]
  have v (w : Fin 4 → ι → Fin 4) (hw : w∈D ∪ U) (i : ι) : WordValid (fun j => w j i) := by
    rcases Finset.mem_union.mp hw with hd|hu
    · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hd
      exact Or.inl fun _ => rfl
    · exact good w hu i
  have m (w : Fin 4 → ι → Fin 4) (hw : w∈D ∪ U) (j : Fin 4) : w j∈S := by
    rcases Finset.mem_union.mp hw with hd|hu
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
      exact hx
    · exact inside w hu j
  have upper := word_count hr h S (D ∪ U) v m
  simpa only [fullCard, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using upper

/-- Any one-coordinate bound gives the stated finite affine-line exponent. -/
theorem four_alphabet_affine_tensor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℝ} (hr : 0 < r) (h : LocalBound r)
    (S : Finset (ι → ℝ)) (T : Finset (Set (ι → ℝ)))
    (cap : ∀ i, (S.image (fun x => x i)).card ≤ 4)
    (lines : ∀ L∈T, ∃ a v : ι → ℝ, v ≠ 0 ∧ L=Set.range (pointAt a v))
    (rich : ∀ L∈T, 4 ≤ (S.filter (fun p => p∈L)).card) :
    (S.card : ℝ) + 2*(T.card : ℝ) ≤ (S.card : ℝ) ^ (4/r) := by
  obtain ⟨Q, card, sub, affine⟩ := affine_line_supports S T cap lines rich
  obtain ⟨S', V, code, scard, vcard, valid, ord, mem⟩ := affine_rank_words S Q cap sub affine
  have upper := indexed_orientations_count hr h S' V code valid ord mem
  rwa [scard,vcard,card] at upper

end Erdos101FourAlphabet

#print axioms Erdos101FourAlphabet.word_count
#print axioms Erdos101FourAlphabet.indexed_orientations_count
#print axioms Erdos101FourAlphabet.four_alphabet_affine_tensor
