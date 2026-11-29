import UniformGap

/-! Finite labelled relations give one coefficient for each alphabet size. -/
namespace Erdos101FiniteAlphabet

open Finset Real Erdos101Entropy Erdos101Tensor

def RealizableRelation {B : ℕ} (R : Finset (Fin 4 → Fin B)) : Prop :=
  ∃ (t : Fin 4 → ℝ) (value : Fin B → ℝ),
    Function.Injective t ∧ t 0 < t 1 ∧ t 1 < t 3 ∧
    (∀ row : R, AffineRow t (fun i => value (row.1 i))) ∧
    Function.Injective (fun (row : R) i => value (row.1 i))

def RelationEntropy {B : ℕ} (r : ℝ) (R : Finset (Fin 4 → Fin B)) : Prop :=
  ∀ p : R → ℝ, (∀ e, 0 ≤ p e) → (∑ e, p e = 1) →
    r * entropy p ≤ ∑ i, entropy (push (fun e : R => e.1 i) p)

theorem uniform_alphabet_entropy (B : ℕ) :
    ∃ r : ℝ, 2 < r ∧ r ≤ 5/2 ∧
      ∀ R : Finset (Fin 4 → Fin B), RealizableRelation R → RelationEntropy r R := by
  classical
  have each (R : Finset (Fin 4 → Fin B)) :
      ∃ r : ℝ, 2 < r ∧ r ≤ 5/2 ∧ (RealizableRelation R → RelationEntropy r R) := by
    by_cases real : RealizableRelation R
    · obtain ⟨t, value, inj, l, h, rows, row_inj⟩ := real
      obtain ⟨r, rg, rc, ent⟩ := affine_entropy_uniform_gap (fun (x : R) i => x.1 i)
        value t inj l h rows row_inj
      exact ⟨r,rg,rc,fun _ => ent⟩
    · exact ⟨5/2,by norm_num,le_rfl,fun h => (real h).elim⟩
  choose coefficient gt cap bound using each
  let pool := (Finset.univ : Finset (Finset (Fin 4 → Fin B))).image coefficient
  have mem (S : Finset (Fin 4 → Fin B)) : coefficient S ∈ pool :=
    Finset.mem_image_of_mem coefficient (Finset.mem_univ S)
  have nonempty : pool.Nonempty := ⟨coefficient ∅,mem ∅⟩
  let r := pool.min' nonempty
  have range : 2 < r ∧ r ≤ 5/2 := by
    obtain ⟨S,_,eq⟩ := Finset.mem_image.mp (show r ∈ pool from Finset.min'_mem _ _)
    exact eq ▸ ⟨gt S,cap S⟩
  refine ⟨r,range.1,range.2,?_⟩
  intro R real p hp total
  have rle : r ≤ coefficient R := Finset.min'_le _ _ (mem R)
  exact (mul_le_mul_of_nonneg_right rle (entropy_nonnegative p hp total)).trans
    (bound R real p hp total)

theorem uniform_alphabet_form (B : ℕ) :
    ∃ r : ℝ, 2 < r ∧ r ≤ 5/2 ∧
      ∀ R : Finset (Fin 4 → Fin B), RealizableRelation R →
        ∀ f : Fin 4 → Fin B → ℝ, (∀ i a, 0 ≤ f i a) →
          form (fun (x : R) i => x.1 i) f ≤ ∏ i, ell r (f i) := by
  obtain ⟨r, lower, upper, laws⟩ := uniform_alphabet_entropy B
  refine ⟨r,lower,upper,?_⟩
  intro R real
  exact of_entropy (fun (x : R) i => x.1 i) (by linarith) (laws R real)

end Erdos101FiniteAlphabet

#print axioms Erdos101FiniteAlphabet.uniform_alphabet_entropy
#print axioms Erdos101FiniteAlphabet.uniform_alphabet_form
