import FormalConjectures.ErdosProblems.«101»
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! Unordered pairs and their unique supporting affine lines. -/

namespace Erdos101AnchorCapacity

open EuclideanGeometry
open scoped Classical

abbrev Point := ℝ²
abbrev PlaneLine := AffineSubspace ℝ Point

noncomputable def onLine (S : Finset Point) (L : PlaneLine) : Finset Point :=
  S.filter (fun p => p ∈ L)

noncomputable def spanOf (points : Finset Point) : PlaneLine :=
  affineSpan ℝ (points : Set Point)

noncomputable def secants (S : Finset Point) : Finset PlaneLine :=
  (S.powersetCard 2).image spanOf

theorem mem_onLine {S : Finset Point} {L : PlaneLine} {p : Point} :
    p ∈ onLine S L ↔ p ∈ S ∧ p ∈ L := Finset.mem_filter

theorem span_of_pair (p q : Point) : spanOf {p, q} = line[ℝ, p, q] := by
  rw [spanOf, Finset.coe_insert, Finset.coe_singleton]

theorem span_contains {S : Finset Point} {p : Point} (hp : p ∈ S) : p ∈ spanOf S :=
  mem_affineSpan ℝ (show p ∈ (S : Set Point) from hp)

/-- Each anchor secant contains the distinct pair that determines it. -/
theorem secant_pair {S : Finset Point} {L : PlaneLine} (hL : L ∈ secants S) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ L = line[ℝ, p, q] := by
  obtain ⟨pair, hm, span⟩ := Finset.mem_image.mp hL
  obtain ⟨sub, count⟩ := Finset.mem_powersetCard.mp hm
  obtain ⟨p, q, ne, rfl⟩ := Finset.card_eq_two.mp count
  rw [span_of_pair] at span
  exact ⟨p, sub (by simp), q, sub (by simp), ne, span.symm⟩

theorem pair_is_secant {S : Finset Point} {p q : Point}
    (hp : p ∈ S) (hq : q ∈ S) (ne : p ≠ q) : line[ℝ, p, q] ∈ secants S := by
  refine Finset.mem_image.mpr ⟨{p,q}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair ne⟩, ?_⟩
  · exact Finset.insert_subset_iff.mpr ⟨hp, Finset.singleton_subset_iff.mpr hq⟩
  · exact span_of_pair p q

private theorem pair_fiber {S : Finset Point} {L : PlaneLine}
    (line : ∃ a b : Point, L = line[ℝ, a, b]) :
    (S.powersetCard 2).filter (fun pair => spanOf pair = L) = (onLine S L).powersetCard 2 := by
  ext pair
  rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨sub, two⟩, eq⟩
    exact ⟨fun p hp => mem_onLine.mpr ⟨sub hp, eq ▸ span_contains hp⟩, two⟩
  · rintro ⟨sub, two⟩
    refine ⟨⟨fun p hp => (mem_onLine.mp (sub hp)).1, two⟩, ?_⟩
    obtain ⟨p, q, ne, rfl⟩ := Finset.card_eq_two.mp two
    have pl := (mem_onLine.mp (sub (by simp : p ∈ ({p, q} : Finset Point)))).2
    have ql := (mem_onLine.mp (sub (by simp : q ∈ ({p, q} : Finset Point)))).2
    obtain ⟨a, b, rfl⟩ := line
    rw [span_of_pair]
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne pl ql ne

/-- A family of distinct lines uses at most the number of unordered pairs of S. -/
theorem pair_budget {S : Finset Point} {K : Finset PlaneLine}
    (line : ∀ L ∈ K, ∃ a b : Point, L = line[ℝ, a, b]) :
    ∑ L ∈ K, (onLine S L).card.choose 2 ≤ S.card.choose 2 := by
  calc
    _ = ∑ L ∈ K, ((S.powersetCard 2).filter (fun pair => spanOf pair = L)).card := by
      apply Finset.sum_congr rfl
      intro L hL
      rw [pair_fiber (line L hL), Finset.card_powersetCard]
    _ = ((S.powersetCard 2).filter (fun pair => spanOf pair ∈ K)).card :=
      Finset.sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ (S.powersetCard 2).card := Finset.card_filter_le _ _
    _ = _ := Finset.card_powersetCard _ _

/-- Every unordered pair of anchors occurs in exactly one anchor-secant fiber. -/
theorem exact_anchor_pairs (B : Finset Point) :
    ∑ L ∈ secants B, (onLine B L).card.choose 2 = B.card.choose 2 := by
  rw [← Finset.card_powersetCard]
  calc
    _ = ∑ L ∈ secants B, ((B.powersetCard 2).filter (fun pair => spanOf pair = L)).card := by
      apply Finset.sum_congr rfl
      intro L hL
      obtain ⟨p, _, q, _, _, line⟩ := secant_pair hL
      rw [pair_fiber ⟨p,q,line⟩, Finset.card_powersetCard]
    _ = _ := (Finset.card_eq_sum_card_image spanOf (B.powersetCard 2)).symm

/-- The no-five hypothesis caps the number of selected points on every affine line. -/
theorem line_load {W : Finset Point} (no5 : NonCollinearFor 5 (W : Set Point))
    {L : PlaneLine} (line : ∃ a b : Point, L = line[ℝ, a, b]) :
    (onLine W L).card ≤ 4 := by
  obtain ⟨a, b, rfl⟩ := line
  by_contra! h
  obtain ⟨X, sub, count⟩ := Finset.exists_subset_card_eq h
  apply no5 (X : Set Point) (fun p hp => (mem_onLine.mp (sub hp)).1) X.finite_toSet (by simpa using count)
  have col : Collinear ℝ (line[ℝ, a, b] : Set Point) := by
    rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ a b)]
    refine ⟨b -ᵥ a, fun x hx => ?_⟩
    obtain ⟨t, h⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
    exact ⟨t, by rw [← h, AffineMap.lineMap_apply]⟩
  exact col.subset (fun p hp => (mem_onLine.mp (sub hp)).2)

theorem twice_choose_two (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; nlinarith

end Erdos101AnchorCapacity

#print axioms Erdos101AnchorCapacity.pair_budget
#print axioms Erdos101AnchorCapacity.exact_anchor_pairs
#print axioms Erdos101AnchorCapacity.line_load
