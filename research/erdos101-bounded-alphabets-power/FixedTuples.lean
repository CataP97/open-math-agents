import PatternGap
import DependentTensor

/-! Count affine tuples with fixed parameters and separate point sets. -/
namespace Erdos101FiniteAlphabet

open Finset Real Erdos101Tensor

noncomputable def affinePattern {B : ℕ} (value : Fin B → ℝ) (t : Fin 4 → ℝ) :
    Finset (Fin 4 → Fin B) := by
  classical
  exact Finset.univ.filter (fun row => AffineRow t (fun i => value (row i)))

theorem pattern_is_realizable {B : ℕ} (value : Fin B → ℝ) (t : Fin 4 → ℝ)
    (vi : Function.Injective value) (ti : Function.Injective t)
    (left : t 0 < t 1) (right : t 1 < t 3) : RealizableRelation (affinePattern value t) := by
  classical
  refine ⟨t,value,ti,left,right,?_,?_⟩
  · intro row
    exact (Finset.mem_filter.mp row.2).2
  · intro x y equality
    apply Subtype.ext
    funext i
    exact vi (congrFun equality i)

noncomputable def fixedTuples {B d : ℕ} (value : Fin d → Fin B → ℝ) (t : Fin 4 → ℝ)
    (S : Fin 4 → Finset (Fin d → Fin B)) : Finset (Fin 4 → Fin d → Fin B) := by
  classical
  exact Finset.univ.filter (fun q =>
    (∀ i, q i ∈ S i) ∧ ∀ j, AffineRow t (fun i => value j (q i j)))

private theorem indicator_ell {X : Type*} [Fintype X] [DecidableEq X]
    (S : Finset X) {r : ℝ} (hr : 0 < r) :
    ell r (fun x => if x ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) ^ r⁻¹ := by
  unfold ell
  congr 1
  have powers (x : X) : (if x ∈ S then (1 : ℝ) else 0)^r = if x ∈ S then 1 else 0 := by
    by_cases mem : x ∈ S <;> simp [mem, hr.ne']
  simp_rw [powers]
  rw [← Finset.sum_filter, show (Finset.univ.filter (fun x => x ∈ S)) = S by ext x; simp]
  simp

theorem fixed_tuple_bound {B d : ℕ} {r : ℝ} (hr : 0 < r)
    (localBound : ∀ R : Finset (Fin 4 → Fin B), RealizableRelation R →
      ∀ f : Fin 4 → Fin B → ℝ, (∀ i a, 0 ≤ f i a) →
      form (fun (x : R) i => x.1 i) f ≤ ∏ i, ell r (f i))
    (value : Fin d → Fin B → ℝ) (vi : ∀ j, Function.Injective (value j))
    (t : Fin 4 → ℝ) (ti : Function.Injective t)
    (left : t 0 < t 1) (right : t 1 < t 3)
    (S : Fin 4 → Finset (Fin d → Fin B)) :
    ((fixedTuples value t S).card : ℝ) ≤ ∏ i, ((S i).card : ℝ)^r⁻¹ := by
  classical
  let E (j : Fin d) : Type := affinePattern (value j) t
  let : ∀ j, Fintype (E j) := fun j => inferInstanceAs (Fintype (affinePattern (value j) t))
  let symbol (j : Fin d) (row : E j) (i : Fin 4) : Fin B := row.1 i
  let word (w : ∀ j, E j) (i : Fin 4) (j : Fin d) := symbol j (w j) i
  let indicator (i : Fin 4) (x : Fin d → Fin B) : ℝ := if x ∈ S i then 1 else 0
  let eligible := (Finset.univ : Finset (∀ j, E j)).filter (fun w => ∀ i, word w i ∈ S i)
  have wi : Function.Injective word := by
    intro w z equality
    funext j
    apply Subtype.ext
    funext i
    exact congrFun (congrFun equality i) j
  have image_eq : eligible.image word = fixedTuples value t S := by
    ext q
    constructor
    · intro h
      obtain ⟨w, wm, rfl⟩ := Finset.mem_image.mp h
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, (Finset.mem_filter.mp wm).2, ?_⟩
      intro j
      exact (Finset.mem_filter.mp (w j).2).2
    · intro h
      obtain ⟨_, qi, qj⟩ := Finset.mem_filter.mp h
      let w (j : Fin d) : E j := ⟨fun i => q i j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,qj j⟩⟩
      exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,qi⟩, rfl⟩
  have count (w : ∀ j, E j) :
      (∏ i, indicator i (word w i)) = if ∀ i, word w i ∈ S i then 1 else 0 := by
    by_cases all : ∀ i, word w i ∈ S i
    · simp [all,indicator]
    · rw [if_neg all]
      obtain ⟨i, neg⟩ := not_forall.mp all
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [indicator,neg])
  have sum_eq : dependentWords E symbol indicator = ((fixedTuples value t S).card : ℝ) := by
    change (∑ w : (∀ j, E j), ∏ i, indicator i (word w i)) = _
    simp_rw [count]
    rw [← Finset.sum_filter]
    change (∑ _w ∈ eligible, (1 : ℝ)) = _
    rw [← image_eq, Finset.card_image_of_injective _ wi]
    simp
  have bound := tensor_dependent hr d E symbol
    (fun j => localBound _ (pattern_is_realizable (value j) t (vi j) ti left right))
    indicator (fun i x => by by_cases inSet : x ∈ S i <;> simp [indicator,inSet])
  rw [sum_eq] at bound
  convert bound using 1
  apply Finset.prod_congr rfl
  intro i _
  exact (indicator_ell (S i) hr).symm

end Erdos101FiniteAlphabet

#print axioms Erdos101FiniteAlphabet.fixed_tuple_bound
