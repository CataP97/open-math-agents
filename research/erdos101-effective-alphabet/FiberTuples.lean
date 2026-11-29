import FixedTuples

/-! Use the first varying coordinate to orient and parameterize each tuple. -/
namespace Erdos101FiniteAlphabet

open Finset

noncomputable def orientedTuples {B d : ℕ} (value : Fin d → Fin B → ℝ)
    (S : Finset (Fin d → Fin B)) : Finset (Fin 4 → Fin d → Fin B) := by
  classical
  exact Finset.univ.filter (fun q => (∀ i, q i ∈ S) ∧ ∃ j : Fin d,
    StrictMono (fun i : Fin 4 => value j (q i j)) ∧
    (∀ k < j, ∀ i, q i k = q 0 k) ∧
    ∀ k, AffineRow (fun i => value j (q i j)) (fun i => value k (q i k)))

noncomputable def fiber {B d : ℕ} (S : Finset (Fin (d+1) → Fin B)) (a : Fin B) :
    Finset (Fin d → Fin B) := by
  classical
  exact (S.filter (fun w => w 0 = a)).image (fun w j => w j.succ)

theorem fiber_member {B d : ℕ} {S : Finset (Fin (d+1) → Fin B)} {w : Fin (d+1) → Fin B}
    (inS : w ∈ S) {a : Fin B} (first : w 0 = a) : (fun j => w j.succ) ∈ fiber S a := by
  classical
  exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨inS,first⟩,rfl⟩

theorem sum_fiber_card {B d : ℕ} (S : Finset (Fin (d+1) → Fin B)) :
    (∑ a : Fin B, (fiber S a).card) = S.card := by
  classical
  have card_fiber (a : Fin B) : (fiber S a).card = (S.filter (fun w => w 0 = a)).card := by
    unfold fiber
    apply Finset.card_image_of_injOn
    intro x xm y ym equality
    funext j
    cases j using Fin.cases with
    | zero => exact (Finset.mem_filter.mp xm).2.trans (Finset.mem_filter.mp ym).2.symm
    | succ j => exact congrFun equality j
  simp_rw [card_fiber, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp [eq_comm]

noncomputable def shapes {B : ℕ} (value : Fin B → ℝ) : Finset (Fin 4 → Fin B) := by
  classical
  exact Finset.univ.filter (fun f => StrictMono (fun i => value (f i)))

theorem shapes_card {B : ℕ} (value : Fin B → ℝ) : (shapes value).card ≤ B^4 := by
  exact (Finset.card_le_univ (shapes value)).trans_eq (by simp)

private def prepend {B d : ℕ} (head : Fin 4 → Fin B) (q : Fin 4 → Fin d → Fin B) :
    Fin 4 → Fin (d+1) → Fin B := fun i => Fin.cons (head i) (q i)

private theorem prepend_injective {B d : ℕ} (head : Fin 4 → Fin B) :
    Function.Injective (prepend (d:=d) head) := by
  intro x y eq
  funext i j
  have same := congrFun (congrFun eq i) j.succ
  simpa only [prepend, Fin.cons_succ] using same

theorem oriented_count_split {B d : ℕ} (value : Fin (d+1) → Fin B → ℝ)
    (S : Finset (Fin (d+1) → Fin B)) :
    (orientedTuples value S).card ≤
      (∑ a : Fin B, (orientedTuples (fun j : Fin d => value j.succ) (fiber S a)).card) +
      (∑ f ∈ shapes (value 0), (fixedTuples (fun j : Fin d => value j.succ)
        (fun i => value 0 (f i)) (fun i => fiber S (f i))).card) := by
  classical
  let tailValue (j : Fin d) := value j.succ
  let inside (a : Fin B) :=
    (orientedTuples tailValue (fiber S a)).image (prepend (fun _ => a))
  let crossing (f : Fin 4 → Fin B) :=
    (fixedTuples tailValue (fun i => value 0 (f i)) (fun i => fiber S (f i))).image (prepend f)
  have cover : orientedTuples value S ⊆
      (Finset.univ.biUnion inside) ∪ ((shapes (value 0)).biUnion crossing) := by
    intro q qm
    obtain ⟨_, points, j, ascending, earlier, lines⟩ := Finset.mem_filter.mp qm
    let tail (i : Fin 4) (k : Fin d) := q i k.succ
    cases j using Fin.cases with
    | zero =>
      let f (i : Fin 4) := q i 0
      have shape : f ∈ shapes (value 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ascending⟩
      have inside_fibers (i : Fin 4) : tail i ∈ fiber S (f i) := fiber_member (points i) rfl
      have in_fixed : tail ∈ fixedTuples tailValue (fun i => value 0 (f i))
          (fun i => fiber S (f i)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside_fibers,fun k => lines k.succ⟩
      refine Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨f,shape,?_⟩))
      refine Finset.mem_image.mpr ⟨tail,in_fixed,?_⟩
      funext i k
      cases k using Fin.cases <;> simp [prepend, f, tail]
    | succ j =>
      let a := q 0 0
      have first (i : Fin 4) : q i 0 = a := earlier 0 (Fin.succ_pos _) i
      have inside_fiber (i : Fin 4) : tail i ∈ fiber S a := fiber_member (points i) (first i)
      have in_oriented : tail ∈ orientedTuples tailValue (fiber S a) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside_fiber,j,ascending,?_,?_⟩
        · intro k kj i
          exact earlier k.succ (Fin.succ_lt_succ_iff.mpr kj) i
        · intro k
          exact lines k.succ
      refine Finset.mem_union.mpr (Or.inl
        (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,?_⟩))
      refine Finset.mem_image.mpr ⟨tail,in_oriented,?_⟩
      funext i k
      cases k using Fin.cases with
      | zero => simpa [prepend] using (first i).symm
      | succ k => simp [prepend,tail]
  calc
    _ ≤ ((Finset.univ.biUnion inside) ∪ ((shapes (value 0)).biUnion crossing)).card :=
      Finset.card_le_card cover
    _ ≤ (Finset.univ.biUnion inside).card + ((shapes (value 0)).biUnion crossing).card :=
      Finset.card_union_le _ _
    _ ≤ (∑ a : Fin B, (inside a).card) + (∑ f ∈ shapes (value 0), (crossing f).card) :=
      Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
    _ = _ := by
      simp only [inside,crossing,tailValue,Finset.card_image_of_injective _ (prepend_injective _)]

end Erdos101FiniteAlphabet

#print axioms Erdos101FiniteAlphabet.sum_fiber_card
#print axioms Erdos101FiniteAlphabet.oriented_count_split
