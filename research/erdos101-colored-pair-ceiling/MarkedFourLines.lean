import ColorPairAccounting
import FormalConjectures.ErdosProblems.«101»

/-! Pair accounting for the marked four-point lines of the registered step. -/

namespace Erdos101ColorPairs

open Finset EuclideanGeometry

/-- A marked four-point line uses one pair within a color and five between
colors. Distinct supporting lines cannot share an ordered cross-color pair. -/
theorem marked_pair_budget {S : Finset ℝ²} {T : Finset (S × S × S)}
    (g : S × S → ℝˣ) (b : (S × S × S) → ℝˣ) (color : ℝ² → Fin 3)
    (lineInj : (T : Set (S × S × S)).InjOn (fun e => line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]))
    (rich : ∀ e ∈ T, line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (colors : ∀ e ∈ T, color e.1 = 0 ∧ color e.2.1 = 1 ∧ color e.2.2 = 2)
    (coeff : ∀ e ∈ T, (g (e.1,e.2.2) : ℝ)+(b e : ℝ)=1 ∧
      (e.2.2 : ℝ²)=(g (e.1,e.2.2) : ℝ) • (e.1 : ℝ²)+(b e : ℝ) • (e.2.1 : ℝ²)) :
    10*T.card + (colorSize S color 0 ^ 2 + colorSize S color 1 ^ 2 + colorSize S color 2 ^ 2)
      ≤ S.card ^ 2 := by
  classical
  let L (e : S × S × S) := line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]
  let Q (e : S × S × S) := S.filter fun p => p ∈ L e
  have size (e : S × S × S) (he : e ∈ T) : (Q e).card = 4 := by
    have eq : ((Q e : Finset ℝ²) : Set ℝ²) = (↑(L e) ∩ (S : Set ℝ²)) := by
      ext p
      simp [Q, and_comm]
    rw [← Set.ncard_coe_finset, eq]
    exact (rich e he).2
  have seen (e : S × S × S) (he : e ∈ T) (i : Fin 3) :
      ∃ x ∈ Q e, color x = i := by
    have first : (e.1 : ℝ²) ∈ Q e :=
      mem_filter.mpr ⟨e.1.property, left_mem_affineSpan_pair _ _ _⟩
    have second : (e.2.1 : ℝ²) ∈ Q e :=
      mem_filter.mpr ⟨e.2.1.property, right_mem_affineSpan_pair _ _ _⟩
    obtain ⟨total, thirdEq⟩ := coeff e he
    have a : (g (e.1,e.2.2) : ℝ) = 1-(b e : ℝ) := by linarith only [total]
    have thirdLine : (e.2.2 : ℝ²) ∈ L e := by
      rw [thirdEq, a, ← AffineMap.lineMap_apply_module]
      exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
    have third : (e.2.2 : ℝ²) ∈ Q e := mem_filter.mpr ⟨e.2.2.property, thirdLine⟩
    obtain ⟨hc₀, hc₁, hc₂⟩ := colors e he
    fin_cases i
    · exact ⟨_, first, hc₀⟩
    · exact ⟨_, second, hc₁⟩
    · exact ⟨_, third, hc₂⟩
  refine block_pair_budget S color T Q (fun _ _ => filter_subset _ _) size seen ?_
  intro e he f hf x y ne xe ye xf yf
  have eLine : line[ℝ,x,y] = L e :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (mem_filter.mp xe).2 (mem_filter.mp ye).2 ne
  have fLine : line[ℝ,x,y] = L f :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (mem_filter.mp xf).2 (mem_filter.mp yf).2 ne
  exact lineInj he hf (eLine.symm.trans fLine)

/-- The density can exceed one fifteenth only when the input set is empty. -/
theorem infeasible_above_one_fifteenth {μ : ℝ} {S : Finset ℝ²} {T : Finset (S × S × S)}
    (pos : S.Nonempty) (above : (1/15 : ℝ) < μ)
    (g : S × S → ℝˣ) (b : (S × S × S) → ℝˣ)
    (lineInj : (T : Set (S × S × S)).InjOn (fun e => line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]))
    (rich : ∀ e ∈ T, line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (colored : ∃ color : ℝ² → Fin 3,
      ∀ e ∈ T, color e.1 = 0 ∧ color e.2.1 = 1 ∧ color e.2.2 = 2)
    (coeff : ∀ e ∈ T, (g (e.1,e.2.2) : ℝ)+(b e : ℝ)=1 ∧
      (e.2.2 : ℝ²)=(g (e.1,e.2.2) : ℝ) • (e.1 : ℝ²)+(b e : ℝ) • (e.2.1 : ℝ²)) :
    ¬ μ*(S.card : ℝ)^2 ≤ T.card := by
  intro dense
  obtain ⟨c, hcolor⟩ := colored
  have cap := imbalance_bound (marked_pair_budget g b c lineInj rich hcolor coeff)
  have npos : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr pos
  have lt : (S.card : ℝ)^2/15 < μ*(S.card : ℝ)^2 := by
    have scaled := mul_lt_mul_of_pos_right above (pow_pos npos 2)
    simpa only [div_mul_eq_mul_div, one_mul] using scaled
  linarith only [cap, lt, dense,
    sq_nonneg ((colorSize S c 0 : ℝ) - colorSize S c 1),
    sq_nonneg ((colorSize S c 1 : ℝ) - colorSize S c 2),
    sq_nonneg ((colorSize S c 2 : ℝ) - colorSize S c 0)]

end Erdos101ColorPairs

#print axioms Erdos101ColorPairs.marked_pair_budget
#print axioms Erdos101ColorPairs.infeasible_above_one_fifteenth
