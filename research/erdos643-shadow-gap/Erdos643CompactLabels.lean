import Mathlib

namespace Erdos643CompactShadow

open Finset

/-- Refine the points of a finite set by a color separating the unequal
ends of each of finitely many permutations. -/
theorem exists_permutation_coloring {A I : Type*} [Fintype A] [Fintype I]
    (f : I → Equiv.Perm A) :
    ∃ c : A → Fin (2 * Fintype.card I + 1), ∀ i a, f i a ≠ a → c (f i a) ≠ c a := by
  classical
  let C := Fin (2 * Fintype.card I + 1)
  have partialColor (s : Finset A) :
      ∃ c : A → C, ∀ a ∈ s, ∀ i, f i a ∈ s → f i a ≠ a → c (f i a) ≠ c a := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert a s hNot ih =>
      obtain ⟨c, hc⟩ := ih
      let neighbor : I ⊕ I → A := Sum.elim (fun i => f i a) (fun i => (f i).symm a)
      let forbidden : Finset C := univ.image (c ∘ neighbor)
      have hSize : forbidden.card < (univ : Finset C).card := by
        refine card_image_le.trans_lt ?_
        simp [C, two_mul]
      obtain ⟨b, _, hb⟩ := exists_mem_notMem_of_card_lt_card hSize
      have hFresh (i) : (b ≠ c (f i a)) ∧ (b ≠ c ((f i).symm a)) := by
        constructor <;> intro h <;> apply hb
        · exact mem_image.mpr ⟨Sum.inl i, mem_univ _, h.symm⟩
        · exact mem_image.mpr ⟨Sum.inr i, mem_univ _, h.symm⟩
      refine ⟨Function.update c a b, ?_⟩
      intro x hx i hy hNe
      rcases mem_insert.mp hx with rfl | hx
      · simpa [Function.update_of_ne hNe,Function.update_self] using (hFresh i).1.symm
      rcases mem_insert.mp hy with h | hy
      · have hxa : x ≠ a := fun h => hNot (h ▸ hx)
        have hx' : x = (f i).symm a := by rw [← h, Equiv.symm_apply_apply]
        rw [h, Function.update_self, Function.update_of_ne hxa, hx']
        exact (hFresh i).2
      · have hyNe : f i x ≠ a := fun e => hNot (e ▸ hy)
        have hxNe : x ≠ a := fun e => hNot (e ▸ hx)
        rw [Function.update_of_ne hyNe, Function.update_of_ne hxNe]
        exact hc x hx i hy hNe
  obtain ⟨c,hc⟩ := partialColor univ
  exact ⟨c,fun i a hn => hc a (mem_univ _) i (mem_univ _) hn⟩

section LinearForms

variable {F : Type*} [Field F]

def linearValue (c u : F × F) : F := c.1 * u.1 + c.2 * u.2

def linearDet (c d : F × F) : F := c.1 * d.2 - c.2 * d.1

def linearPair (c d : F × F) (h : linearDet c d ≠ 0) : (F × F) ≃ (F × F) where
  toFun u := (linearValue c u, linearValue d u)
  invFun u := ((d.2 * u.1 - c.2 * u.2) / linearDet c d,
    (c.1 * u.2 - d.1 * u.1) / linearDet c d)
  left_inv u := by
    apply Prod.ext <;> dsimp <;> field_simp [h] <;> unfold linearValue linearDet <;> ring
  right_inv u := by
    apply Prod.ext <;> dsimp <;> unfold linearValue <;> field_simp [h] <;> unfold linearDet <;> ring

def oldRow : Fin 3 → F × F := ![(1,0),(0,1),(1,1)]

def scaledOldRow : Fin 3 → F × F := ![(2,0),(0,3),(1,1)]

def newRow : Fin 3 → F × F := ![(1,-2),(-1,1),(2,3)]

def changeScale : Fin 3 → F := ![2,3,1]

def auxiliaryRow : Fin 2 → F × F := ![(1,3),(1,4)]

def vertexRow : Fin 3 ⊕ Fin 2 → F × F := Sum.elim oldRow auxiliaryRow

def terminalValue (u : F × F) (i : Fin 3) : F := linearValue (oldRow i) u

theorem scaledOldValue (u : F × F) (i : Fin 3) :
    linearValue (scaledOldRow i) u = changeScale i * terminalValue u i := by
  fin_cases i <;> simp [scaledOldRow,changeScale,terminalValue,oldRow,linearValue]

def transition (j : Fin 2) (i : Fin 3)
    (hOld : linearDet (auxiliaryRow (F := F) j) (scaledOldRow i) ≠ 0)
    (hNew : linearDet (auxiliaryRow (F := F) j) (newRow i) ≠ 0) : Equiv.Perm (F × F) :=
  (linearPair (auxiliaryRow j) (newRow i) hNew).trans
    (linearPair (auxiliaryRow j) (scaledOldRow i) hOld).symm

theorem transition_iff {j : Fin 2} {i : Fin 3}
    (hOld : linearDet (auxiliaryRow (F := F) j) (scaledOldRow i) ≠ 0)
    (hNew : linearDet (auxiliaryRow (F := F) j) (newRow i) ≠ 0) (u v : F × F) :
    transition j i hOld hNew u = v ↔
      linearValue (auxiliaryRow j) u = linearValue (auxiliaryRow j) v ∧
        linearValue (newRow i) u = linearValue (scaledOldRow i) v := by
  change (linearPair (auxiliaryRow j) (scaledOldRow i) hOld).symm _ = v ↔ _
  rw [Equiv.symm_apply_eq]
  exact ⟨Prod.mk.inj,fun h => Prod.ext h.1 h.2⟩

end LinearForms

end Erdos643CompactShadow
