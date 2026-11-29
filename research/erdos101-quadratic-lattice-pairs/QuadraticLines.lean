import QuadraticFactor
import PairBudget

/-! Four-mark lines on two quadratic lattice graphs. -/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos101QuadraticPairs

open Finset Erdos101Parabolic Erdos101CurvedStrip

noncomputable def mark (q : Quadratic) (u : ℤ) : ℝ² :=
  planeXY u (q.eval u)

@[simp] theorem mark_x (q : Quadratic) (u : ℤ) : mark q u 0 = (u : ℝ) := by
  simp [mark]

@[simp] theorem mark_y (q : Quadratic) (u : ℤ) : mark q u 1 = (q.eval u : ℝ) := by
  simp [mark]

theorem mark_eq_iff {p q : Quadratic} {u v : ℤ} :
    mark p u = mark q v ↔ u=v ∧ p.eval u=q.eval v := by
  constructor
  · intro h
    have hx := congrArg (fun P : ℝ² => P 0) h
    have hy := congrArg (fun P : ℝ² => P 1) h
    simp only [mark_x] at hx
    simp only [mark_y] at hy
    exact ⟨by exact_mod_cast hx, by exact_mod_cast hy⟩
  · rintro ⟨rfl,h⟩
    simp [mark,h]

noncomputable def marks (q : Quadratic) : ℤ ↪ ℝ² where
  toFun := mark q
  inj' := by
    intro u v h
    exact (mark_eq_iff.mp h).1

noncomputable def hits (q : Quadratic) (X : Finset ℤ) (L : AffineSubspace ℝ ℝ²) :
    Finset ℤ := by
  classical
  exact X.filter (fun u => mark q u ∈ L)

theorem mem_hits {q : Quadratic} {X : Finset ℤ} {L : AffineSubspace ℝ ℝ²} {u : ℤ} :
    u ∈ hits q X L ↔ u∈X ∧ mark q u∈L := by
  classical
  exact mem_filter

theorem on_affine_marks (q : Quadratic) (X : Finset ℤ) (L : AffineSubspace ℝ ℝ²) :
    onAffine (X.map (marks q)) L = (hits q X L).map (marks q) := by
  classical
  ext P
  simp only [mem_onAffine,mem_map,mem_hits]
  change ((∃ u∈X, mark q u = P) ∧ P∈L) ↔ ∃ u, (u∈X ∧ mark q u∈L) ∧ mark q u=P
  constructor
  · rintro ⟨⟨u,hu,rfl⟩,hL⟩
    exact ⟨u,⟨hu,hL⟩,rfl⟩
  · rintro ⟨u,⟨hu,hL⟩,rfl⟩
    exact ⟨⟨u,hu,rfl⟩,hL⟩

theorem graph_hits_bound {q : Quadratic} (nonzero : q.leading ≠ 0)
    (X : Finset ℤ) (c : ℝ×ℝ) : (hits q X (graphLine c)).card ≤ 2 := by
  classical
  let T := hits q X (graphLine c)
  by_contra! large
  change 2 < T.card at large
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1 < T.card by omega)
  have in_pair : T ⊆ ({u,v} : Finset ℤ) := by
    intro w hw
    have at_u := mem_graphLine.mp (mem_hits.mp hu).2
    have at_v := mem_graphLine.mp (mem_hits.mp hv).2
    have at_w := mem_graphLine.mp (mem_hits.mp hw).2
    simp only [mark_x,mark_y] at at_u at_v at_w
    have h := eval_secant_factor uv at_u at_v w
    rw [at_w,sub_self] at h
    have ha : (q.leading : ℝ) ≠ 0 := by exact_mod_cast nonzero
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases mul_eq_zero.mp h.symm with h | h
    · have he := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha)
      left
      exact_mod_cast he
    · have he := sub_eq_zero.mp h
      right
      exact_mod_cast he
  have hcard : T.card ≤ ({u,v}:Finset ℤ).card := card_le_card in_pair
  rw [card_pair uv] at hcard
  omega

theorem vertical_hits_bound (q : Quadratic) (X : Finset ℤ) (x : ℝ) :
    (hits q X (verticalAt x)).card ≤ 1 := by
  apply card_le_one.mpr
  intro u hu v hv
  have hx := mem_verticalAt.mp (mem_hits.mp hu).2
  have hy := mem_verticalAt.mp (mem_hits.mp hv).2
  simp only [mark_x] at hx hy
  exact_mod_cast hx.trans hy.symm

theorem on_affine_union (A B : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    onAffine (A ∪ B) L = onAffine A L ∪ onAffine B L := by
  classical
  ext P
  simp only [mem_onAffine,mem_union]
  tauto

noncomputable def pointSet (p q : Quadratic) (X Y : Finset ℤ) : Finset ℝ² := by
  classical
  exact X.map (marks p) ∪ Y.map (marks q)

theorem four_hits {p q : Quadratic} (hp : p.leading ≠ 0) (hq : q.leading ≠ 0)
    {X Y : Finset ℤ} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (pointSet p q X Y : Set ℝ²)) :
    (∃ c, L = graphLine c) ∧ (hits p X L).card=2 ∧ (hits q Y L).card=2 ∧
      Disjoint ((hits p X L).map (marks p)) ((hits q Y L).map (marks q)) := by
  classical
  have full := exact_four hL
  change (onAffine (X.map (marks p) ∪ Y.map (marks q)) L).card=4 at full
  rw [on_affine_union, on_affine_marks, on_affine_marks] at full
  obtain ⟨a,_,b,_,different,span⟩ := spanning_pair hL
  have shape : (∃ x, L=verticalAt x) ∨ ∃ c, L=graphLine c := by
    rw [span]
    exact line_form different
  have vertical_impossible : ¬ ∃ x, L=verticalAt x := by
    rintro ⟨x,rfl⟩
    have aBound := vertical_hits_bound p X x
    have bBound := vertical_hits_bound q Y x
    have unionBound := card_union_le (s := (hits p X (verticalAt x)).map (marks p))
      (t := (hits q Y (verticalAt x)).map (marks q))
    rw [card_map,card_map,full] at unionBound
    omega
  have graph := shape.resolve_left vertical_impossible
  obtain ⟨c,rfl⟩ := graph
  refine ⟨⟨c,rfl⟩, ?_⟩
  have aBound := graph_hits_bound hp X c
  have bBound := graph_hits_bound hq Y c
  have unionInt := card_union_add_card_inter (s := (hits p X (graphLine c)).map (marks p))
    (t := (hits q Y (graphLine c)).map (marks q))
  rw [card_map,card_map,full] at unionInt
  refine ⟨by omega, by omega, ?_⟩
  rw [disjoint_iff_inter_eq_empty, ←card_eq_zero]
  omega

end Erdos101QuadraticPairs

#print axioms Erdos101QuadraticPairs.graph_hits_bound
#print axioms Erdos101QuadraticPairs.vertical_hits_bound
#print axioms Erdos101QuadraticPairs.four_hits
