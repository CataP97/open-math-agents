import AffineRows
import JointEntropy

/-! Affine geometry makes the summed pair entropy inequality strict. -/
namespace Erdos101FiniteAlphabet

open Finset Real Erdos101Entropy

private theorem positive_push_has_source {E A : Type*} [Fintype E] [DecidableEq A]
    (f : E → A) (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) {a : A}
    (positive : 0 < push f p a) : ∃ e, f e = a ∧ 0 < p e := by
  by_contra! absent
  have term (e : E) : (if f e = a then p e else 0) = 0 := by
    by_cases eq : f e = a
    · rw [if_pos eq]
      exact le_antisymm (absent e eq) (hp e)
    · simp [eq]
  have zero : push f p a = 0 := by unfold push; simp [term]
  exact (ne_of_gt positive) zero

theorem affine_entropy_strict {E A : Type*} [Fintype E] [Fintype A] [DecidableEq A]
    (symbol : E → Fin 4 → A) (value : A → ℝ) (t : Fin 4 → ℝ)
    (t_inj : Function.Injective t) (left : t 0 < t 1) (right : t 1 < t 3)
    (rows : ∀ e, AffineRow t (fun i => value (symbol e i)))
    (row_inj : Function.Injective (fun e i => value (symbol e i)))
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) (total : ∑ e, p e = 1)
    (many : ∃ e f, e ≠ f ∧ 0 < p e ∧ 0 < p f) :
    2 * entropy p < ∑ i : Fin 4, entropy (push (fun e => symbol e i) p) := by
  classical
  let H (i : Fin 4) := entropy (push (fun e => symbol e i) p)
  let view (e : E) (i : Fin 4) := value (symbol e i)
  let R := (Finset.univ.filter (fun e => 0 < p e)).image view
  have paired (i j : Fin 4) (ij : i ≠ j) :
      entropy p ≤ H i + H j ∧
        (entropy p = H i + H j →
        ∀ a b, push (fun e => (symbol e i, symbol e j)) p (a,b) =
          push (fun e => symbol e i) p a * push (fun e => symbol e j) p b) := by
    apply pair_entropy _ _ _ p hp total
    intro e f equal
    exact row_inj (affine_row_pair_injective t_inj (rows e) (rows f) ij
      (congrArg value (congrArg Prod.fst equal)) (congrArg value (congrArg Prod.snd equal)))
  have member {e : E} (he : 0 < p e) : view e ∈ R := by
    exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩, rfl⟩
  have origin (i : Fin 4) {a : ℝ} (h : a ∈ values R i) :
      ∃ e, 0 < p e ∧ view e i = a := by
    unfold values at h
    obtain ⟨row, mr, eq⟩ := Finset.mem_image.mp h
    obtain ⟨e, me, rfl⟩ := Finset.mem_image.mp mr
    exact ⟨e, (Finset.mem_filter.mp me).2, eq⟩
  have realrows : ∀ x ∈ R, AffineRow t x := by
    intro x hx
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
    exact rows e
  obtain ⟨e, f, ef, ep, fp⟩ := many
  have cardinal : 1 < R.card := by
    have sub : ({view e, view f} : Finset (Fin 4 → ℝ)) ⊆ R :=
      Finset.insert_subset (member ep) (Finset.singleton_subset_iff.mpr (member fp))
    have h := Finset.card_le_card sub
    rw [Finset.card_pair (fun eq => ef (row_inj eq))] at h
    omega
  have full (i j : Fin 4) (ij : i ≠ j) (equal : entropy p = H i + H j) :
      Rectangular R i j := by
    intro a ha b hb
    obtain ⟨u, up, ua⟩ := origin i ha
    obtain ⟨v, vp, vb⟩ := origin j hb
    have product := (paired i j ij).2 equal (symbol u i) (symbol v j)
    have ppos : 0 < push (fun e => (symbol e i, symbol e j)) p
        (symbol u i, symbol v j) := by
      rw [product]
      exact mul_pos (up.trans_le (push_at_least (fun e => symbol e i) p hp u))
        (vp.trans_le (push_at_least (fun e => symbol e j) p hp v))
    obtain ⟨w, matched, wp⟩ := positive_push_has_source _ p hp ppos
    exact ⟨view w, member wp, (congrArg value (congrArg Prod.fst matched)).trans ua,
      (congrArg value (congrArg Prod.snd matched)).trans vb⟩
  change 2 * entropy p < ∑ i, H i
  by_contra! small
  have sum : (∑ i, H i) = H 0 + H 1 + H 2 + H 3 := by
    simp [Fin.sum_univ_succ, add_assoc]
  rw [sum] at small
  have h03 := (paired 0 3 (by decide)).1
  have h12 := (paired 1 2 (by decide)).1
  have h01 := (paired 0 1 (by decide)).1
  have h23 := (paired 2 3 (by decide)).1
  have h13 := (paired 1 3 (by decide)).1
  have h02 := (paired 0 2 (by decide)).1
  exact affine_rows_not_rectangular t_inj left right realrows cardinal
    ⟨full 0 3 (by decide) (by linarith only [small, h03, h12]),
      full 0 1 (by decide) (by linarith only [small, h01, h23]),
      full 1 3 (by decide) (by linarith only [small, h13, h02])⟩

end Erdos101FiniteAlphabet

#print axioms Erdos101FiniteAlphabet.affine_entropy_strict
