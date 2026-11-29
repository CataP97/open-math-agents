import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! In the four-value cube, a varying coordinate has two admissible
oriented endpoint pairs, and a constant coordinate has four. -/

namespace Erdos101ProjectionPolynomial

private def allowed : Finset (Fin 4 × Fin 4) :=
  {(0,0),(1,1),(2,2),(3,3),(0,3),(3,0)}

abbrev Cube (d : ℕ) := Fin d → Fin 4

private abbrev EndpointPairs (d : ℕ) :=
  {p : Cube d × Cube d // ∀ i, (p.1 i,p.2 i) ∈ allowed}

private def coordinates (d : ℕ) :
    EndpointPairs d ≃ (Fin d → {p : Fin 4 × Fin 4 // p∈allowed}) where
  toFun p i := ⟨(p.val.1 i,p.val.2 i),p.property i⟩
  invFun pairs := ⟨(fun i => (pairs i).val.1,fun i => (pairs i).val.2),
    fun i => (pairs i).property⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl rfl
  right_inv pairs := by
    funext i
    apply Subtype.ext
    exact Prod.ext rfl rfl

private lemma diag_allowed (a : Fin 4) : (a,a)∈allowed := by
  fin_cases a <;> decide

private def diagonal (d : ℕ) :
    {p : EndpointPairs d // p.val.1 = p.val.2} ≃ Cube d where
  toFun p := p.val.val.1
  invFun p := ⟨⟨(p,p),fun i => diag_allowed (p i)⟩, rfl⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl p.property
  right_inv _ := rfl

theorem oriented_endpoint_count (d : ℕ) : Fintype.card (EndpointPairs d)=6^d := by
  have local_count : Fintype.card {p : Fin 4 × Fin 4 // p∈allowed}=6 := by decide
  rw [Fintype.card_congr (coordinates d),Fintype.card_pi_const,local_count]

theorem distinct_endpoint_count (d : ℕ) :
    Fintype.card {p : EndpointPairs d // p.val.1 ≠ p.val.2}=6^d-4^d := by
  rw [Fintype.card_subtype_compl (fun p : EndpointPairs d => p.val.1 = p.val.2),
    oriented_endpoint_count,Fintype.card_congr (diagonal d),Fintype.card_pi_const]
  simp

end Erdos101ProjectionPolynomial

#print axioms Erdos101ProjectionPolynomial.oriented_endpoint_count
#print axioms Erdos101ProjectionPolynomial.distinct_endpoint_count
