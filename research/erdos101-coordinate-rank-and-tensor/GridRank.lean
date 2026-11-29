import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open Finset
open scoped BigOperators

namespace Erdos101GridRank

section Core

variable {V : Type*} [DecidableEq V]

def inside (E : Finset (Finset V)) (U : Finset V) : Finset (Finset V) :=
  E.filter (fun e ↦ e ⊆ U)

def degreeWithin (E : Finset (Finset V)) (U : Finset V) (v : V) : ℕ :=
  ((inside E U).filter (fun e ↦ v ∈ e)).card

private theorem inside_erase (E : Finset (Finset V)) (U : Finset V) (v : V) :
    inside E (U.erase v) = (inside E U).filter (fun e ↦ v ∉ e) := by
  ext e
  simp only [inside, mem_filter, subset_erase, and_assoc]

private theorem degree_add_inside_erase (E : Finset (Finset V)) (U : Finset V) (v : V) :
    degreeWithin E U v + (inside E (U.erase v)).card = (inside E U).card := by
  rw [degreeWithin, inside_erase]
  exact card_filter_add_card_filter_not (s := inside E U) (fun e ↦ v ∈ e)

/-- Maximizing a quadratically penalized edge count gives a core with an
exact surplus and an exact lower bound on every retained degree. -/
theorem quadratic_core (S : Finset V) (E : Finset (Finset V)) (c : ℝ) :
    ∃ U ⊆ S,
      ((inside E S).card : ℝ) - c * (S.card : ℝ)^2 ≤
        ((inside E U).card : ℝ) - c * (U.card : ℝ)^2 ∧
      ∀ v ∈ U, c * (2 * (U.card : ℝ) - 1) ≤ (degreeWithin E U v : ℝ) := by
  let score (U : Finset V) := ((inside E U).card : ℝ) - c * (U.card : ℝ)^2
  obtain ⟨U, hU, hmax⟩ := S.powerset.exists_max_image score
    ⟨S, mem_powerset.mpr (Subset.rfl)⟩
  have hUS : U ⊆ S := mem_powerset.mp hU
  refine ⟨U, hUS, hmax S (mem_powerset.mpr (Subset.rfl)), ?_⟩
  intro v hv
  have he : U.erase v ⊆ S := (erase_subset _ _).trans hUS
  have hcut := hmax (U.erase v) (mem_powerset.mpr he)
  change ((inside E (U.erase v)).card : ℝ) - c * ((U.erase v).card : ℝ)^2 ≤
    ((inside E U).card : ℝ) - c * (U.card : ℝ)^2 at hcut
  have hcard : ((U.erase v).card : ℝ) = (U.card : ℝ) - 1 :=
    cast_card_erase_of_mem hv
  have hadd : (degreeWithin E U v : ℝ) + ((inside E (U.erase v)).card : ℝ) =
      ((inside E U).card : ℝ) := by
    exact_mod_cast degree_add_inside_erase E U v
  rw [hcard, ← hadd] at hcut
  calc
    c * (2 * (U.card : ℝ) - 1) =
        c * (U.card : ℝ)^2 - c * ((U.card : ℝ) - 1)^2 := by ring
    _ ≤ (degreeWithin E U v : ℝ) := by linarith

/-- Four-element edges with pairwise intersections of size at most one
use six distinct unordered pairs apiece. -/
theorem four_edges_pair_bound (U : Finset V) (E : Finset (Finset V))
    (hfour : ∀ e ∈ E, e.card = 4)
    (hlinear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1) :
    6 * (inside E U).card ≤ U.card.choose 2 := by
  let K := inside E U
  let pairSet (e : Finset V) := e.powersetCard 2
  have hdisj : (K : Set (Finset V)).PairwiseDisjoint pairSet := by
    intro e he f hf hne
    refine disjoint_left.mpr fun p hpe hpf ↦ ?_
    obtain ⟨hpe', hpc⟩ := mem_powersetCard.mp hpe
    obtain ⟨hpf', _⟩ := mem_powersetCard.mp hpf
    have hsize := card_le_card (subset_inter hpe' hpf')
    have hin := hlinear e (mem_filter.mp (mem_coe.mp he)).1
      f (mem_filter.mp (mem_coe.mp hf)).1 hne
    omega
  have hsub : K.biUnion pairSet ⊆ U.powersetCard 2 := by
    intro p hp
    obtain ⟨e, he, hpe⟩ := mem_biUnion.mp hp
    obtain ⟨hpe', hpc⟩ := mem_powersetCard.mp hpe
    exact mem_powersetCard.mpr ⟨hpe'.trans (mem_filter.mp he).2, hpc⟩
  have hsize : (K.biUnion pairSet).card ≤ U.card.choose 2 :=
    (card_powersetCard 2 U) ▸ card_le_card hsub
  rw [card_biUnion hdisj] at hsize
  calc
    6 * K.card = ∑ _ ∈ K, 6 := by simp [mul_comm]
    _ = ∑ e ∈ K, (pairSet e).card := by
      apply sum_congr rfl
      intro e he
      simpa only [pairSet, card_powersetCard, hfour e (mem_filter.mp he).1] using
        (show 6 = (4 : ℕ).choose 2 by decide)
    _ ≤ U.card.choose 2 := hsize

end Core

section Monomials

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The least nonzero coordinate and the later permitted coordinates encode
every nonzero exponent vector. Here the coordinate alphabet has size `q+1`. -/
theorem monomial_card_le (q : ℕ) (A : Finset (V → Fin (q + 1))) (next : V → Finset V)
    (hs : ∀ f ∈ A, ∀ v w : V, v < w → f v ≠ 0 → f w ≠ 0 → w ∈ next v) :
    A.card ≤ 1 + q * ∑ v : V, (q + 1) ^ (next v).card := by
  classical
  let H (v : V) := A.filter (fun f ↦ f v ≠ 0 ∧ ∀ w < v, f w = 0)
  have hcount (v : V) : (H v).card ≤ q * (q + 1) ^ (next v).card := by
    let get : ↥(H v) → {x : Fin (q + 1) // x ≠ 0} × (↥(next v) → Fin (q + 1)) :=
      fun f ↦ (⟨f.val v, (mem_filter.mp f.property).2.1⟩, fun w ↦ f.val w)
    have hinj : Function.Injective get := by
      intro f g he
      apply Subtype.ext
      funext w
      obtain ⟨hfA, hfv, hfprev⟩ := mem_filter.mp f.property
      obtain ⟨hgA, hgv, hgprev⟩ := mem_filter.mp g.property
      rcases lt_trichotomy w v with hlt | rfl | hgt
      · rw [hfprev w hlt, hgprev w hlt]
      · exact congrArg (fun p ↦ p.1.val) he
      · by_cases hn : w ∈ next v
        · exact congrArg (fun p ↦ p.2 ⟨w, hn⟩) he
        · have hfw : f.val w = 0 := not_not.mp (fun h ↦ hn (hs _ hfA v w hgt hfv h))
          have hgw : g.val w = 0 := not_not.mp (fun h ↦ hn (hs _ hgA v w hgt hgv h))
          rw [hfw, hgw]
    have hpositive : Fintype.card {x : Fin (q + 1) // x ≠ 0} = q := by
      rw [Fintype.card_subtype_compl (fun x : Fin (q + 1) ↦ x = 0)]
      simp
    simpa [Fintype.card_prod, Fintype.card_pi, hpositive] using
      Fintype.card_le_of_injective get hinj
  let F := (univ : Finset V).biUnion H
  have hcover : A ⊆ insert (fun _ ↦ 0) F := by
    intro f hf
    by_cases hz : ∀ w, f w = 0
    · exact mem_insert.mpr (Or.inl (funext hz))
    · let support := (univ : Finset V).filter (fun w ↦ f w ≠ 0)
      have hsup : support.Nonempty := by
        push Not at hz
        obtain ⟨w, hw⟩ := hz
        exact ⟨w, by simp [support, hw]⟩
      let v := support.min' hsup
      have hfv : f v ≠ 0 := (mem_filter.mp (min'_mem support hsup)).2
      have hprev (w : V) (hw : w < v) : f w = 0 := by
        by_contra hfw
        have hm : w ∈ support := by simp [support, hfw]
        exact (not_lt_of_ge (min'_le support w hm)) hw
      exact mem_insert.mpr (Or.inr (mem_biUnion.mpr
        ⟨v, mem_univ v, mem_filter.mpr ⟨hf, hfv, hprev⟩⟩))
  calc
    A.card ≤ (insert (fun _ ↦ 0) F).card := card_le_card hcover
    _ ≤ F.card + 1 := card_insert_le _ _
    _ ≤ (∑ v : V, (H v).card) + 1 := Nat.add_le_add_right card_biUnion_le 1
    _ ≤ 1 + q * ∑ v : V, (q + 1) ^ (next v).card := by
      rw [add_comm _ 1, Finset.mul_sum]
      exact Nat.add_le_add_left (Finset.sum_le_sum fun v _ ↦ hcount v) 1

end Monomials

/-- Every nonempty finite graph of minimum degree at least `d` must
contain at least `d(d+1)/2` edges. -/
theorem min_degree_edge_bound {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hd : ∀ v, d ≤ G.degree v) :
    d * (d + 1) ≤ 2 * G.edgeFinset.card := by
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  have hcard : d + 1 ≤ Fintype.card V :=
    Nat.succ_le_of_lt ((hd v).trans_lt (G.degree_lt_card_verts v))
  calc
    d * (d + 1) ≤ d * Fintype.card V := Nat.mul_le_mul_left d hcard
    _ = ∑ _ : V, d := by simp [mul_comm]
    _ ≤ ∑ v, G.degree v := sum_le_sum fun v _ ↦ hd v
    _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges

#print axioms quadratic_core
#print axioms four_edges_pair_bound
#print axioms monomial_card_le
#print axioms min_degree_edge_bound

end Erdos101GridRank
