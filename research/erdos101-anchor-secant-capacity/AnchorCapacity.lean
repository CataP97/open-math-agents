import IncidencePairs

/-! Capacity of the anchor secants and the pairs they reserve. -/

namespace Erdos101AnchorCapacity

open EuclideanGeometry
open scoped Classical

noncomputable def generated (W B : Finset Point) : Finset Point :=
  (W \ B).filter (fun p => 2 ≤ ((secants B).filter (fun L => p ∈ L)).card)

theorem generated_subset (W B : Finset Point) : generated W B ⊆ W \ B :=
  Finset.filter_subset _ _

/-- Two different anchor secants through a nonanchor place it in the generated support. -/
theorem mem_generated {W B : Finset Point} {p a b c d : Point}
    (hp : p ∈ W \ B) (aB : a ∈ B) (bB : b ∈ B) (cB : c ∈ B) (dB : d ∈ B)
    (non : line[ℝ, a, b] ≠ line[ℝ, c, d]) (one : p ∈ line[ℝ, a, b])
    (two : p ∈ line[ℝ, c, d]) : p ∈ generated W B := by
  have ne_of_outside {x y : Point} (hx : x ∈ B) (h : p ∈ line[ℝ, x, y]) : x ≠ y := by
    rintro rfl
    have eq : p = x := by simpa [AffineSubspace.mem_affineSpan_singleton] using h
    exact (Finset.mem_sdiff.mp hp).2 (eq.symm ▸ hx)
  apply Finset.mem_filter.mpr
  refine ⟨hp, ?_⟩
  calc
    2 = ({line[ℝ, a, b], line[ℝ, c, d]} : Finset PlaneLine).card := (Finset.card_pair non).symm
    _ ≤ _ := Finset.card_le_card (Finset.insert_subset_iff.mpr
      ⟨Finset.mem_filter.mpr ⟨pair_is_secant aB bB (ne_of_outside aB one), one⟩,
        Finset.singleton_subset_iff.mpr
          (Finset.mem_filter.mpr ⟨pair_is_secant cB dB (ne_of_outside cB two), two⟩)⟩)

private theorem anchors_at_least_two {B : Finset Point} {L : PlaneLine} (hL : L ∈ secants B) :
    2 ≤ (onLine B L).card := by
  obtain ⟨p,hp,q,hq,ne,rfl⟩ := secant_pair hL
  calc
    2 = ({p,q} : Finset Point).card := (Finset.card_pair ne).symm
    _ ≤ _ := Finset.card_le_card (Finset.insert_subset_iff.mpr
      ⟨mem_onLine.mpr ⟨hp,left_mem_affineSpan_pair ..⟩,
        Finset.singleton_subset_iff.mpr (mem_onLine.mpr ⟨hq,right_mem_affineSpan_pair ..⟩)⟩)

private theorem combined_load {W B : Finset Point} (sub : B ⊆ W)
    (no5 : NonCollinearFor 5 (W : Set Point)) {L : PlaneLine} (hL : L ∈ secants B) :
    (onLine B L).card + (onLine (generated W B) L).card ≤ 4 := by
  have disjoint : Disjoint (onLine B L) (onLine (generated W B) L) := by
    apply Finset.disjoint_left.mpr
    intro p ha hg
    exact (Finset.mem_sdiff.mp (generated_subset W B (mem_onLine.mp hg).1)).2 (mem_onLine.mp ha).1
  have all : onLine B L ∪ onLine (generated W B) L ⊆ onLine W L := by
    intro p hp
    rcases Finset.mem_union.mp hp with ha | hg
    · exact mem_onLine.mpr ⟨sub (mem_onLine.mp ha).1,(mem_onLine.mp ha).2⟩
    · exact mem_onLine.mpr ⟨(Finset.mem_sdiff.mp (generated_subset W B (mem_onLine.mp hg).1)).1,
        (mem_onLine.mp hg).2⟩
  obtain ⟨p, _, q, _, _, shape⟩ := secant_pair hL
  have cap := line_load no5 ⟨p, q, shape⟩
  rw [← Finset.card_union_of_disjoint disjoint]
  exact (Finset.card_le_card all).trans cap

private theorem incidences {W B : Finset Point} :
    2 * (generated W B).card ≤ ∑ L ∈ secants B, (onLine (generated W B) L).card := by
  let D := generated W B
  let K := secants B
  calc
    _ = ∑ _p ∈ D, 2 := by simp [D, mul_comm]
    _ ≤ ∑ p ∈ D, (K.filter (fun L => p ∈ L)).card :=
      Finset.sum_le_sum fun _ hp => (Finset.mem_filter.mp hp).2
    _ = _ := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (p : Point) (L : PlaneLine) => p ∈ L)

def excessLoad (b : ℕ) : ℕ :=
  if b = 3 then 5 else if b = 4 then 12 else 0

private theorem weighted_capacity {b d : ℕ} (b2 : 2 ≤ b) (hd : b + d ≤ 4) :
    excessLoad b + d ≤ 2 * b.choose 2 := by
  have b4 : b ≤ 4 := by omega
  interval_cases b <;> norm_num [excessLoad, Nat.choose] <;> omega

/-- Three-anchor and four-anchor secants cost five and twelve incidence slots. -/
theorem weighted_anchor_capacity {W B : Finset Point} (sub : B ⊆ W)
    (no5 : NonCollinearFor 5 (W : Set Point)) :
    2 * (generated W B).card + ∑ L ∈ secants B, excessLoad (onLine B L).card ≤
      2 * B.card.choose 2 := by
  let D := generated W B
  let K := secants B
  calc
    _ ≤ (∑ L ∈ K, (onLine D L).card) + ∑ L ∈ K, excessLoad (onLine B L).card :=
      Nat.add_le_add_right incidences _
    _ = ∑ L ∈ K, (excessLoad (onLine B L).card + (onLine D L).card) := by
      rw [Finset.sum_add_distrib, add_comm]
    _ ≤ ∑ L ∈ K, 2 * (onLine B L).card.choose 2 := Finset.sum_le_sum fun L hL =>
      weighted_capacity (anchors_at_least_two hL) (combined_load sub no5 hL)
    _ = _ := by rw [← Finset.mul_sum, exact_anchor_pairs]

/-- Dense generated triples and anchor secants share a single pair budget. -/
theorem reserved_pairs {W B : Finset Point} (sub : B ⊆ W)
    (no5 : NonCollinearFor 5 (W : Set Point)) {A : Finset PlaneLine}
    (lines : ∀ L ∈ A, ∃ a b : Point, L = line[ℝ, a, b])
    (avoids : ∀ L ∈ A, ∀ p ∈ B, p ∉ L)
    (rich : ∀ L ∈ A, 3 ≤ (onLine (generated W B) L).card) :
    let D := generated W B
    let K := secants B
    3 * A.card + 2 * D.card ≤ D.card.choose 2 + K.card := by
  dsimp only
  let D := generated W B
  let K := secants B
  have sep : Disjoint A K := by
    apply Finset.disjoint_left.mpr
    intro L hA hK
    obtain ⟨p,hp,q,_,_,rfl⟩ := secant_pair hK
    exact avoids _ hA p hp (left_mem_affineSpan_pair ..)
  have whole := pair_budget (S := D) (K := A ∪ K) (by
    intro L hL
    rcases Finset.mem_union.mp hL with ha | hk
    · exact lines L ha
    · obtain ⟨p, _, q, _, _, shape⟩ := secant_pair hk
      exact ⟨p,q,shape⟩)
  rw [Finset.sum_union sep] at whole
  have main : 3 * A.card ≤ ∑ L ∈ A, (onLine D L).card.choose 2 := calc
    _ = ∑ _L ∈ A, 3 := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun L hL => (show 3 = Nat.choose 3 2 by decide) ▸
      Nat.choose_le_choose 2 (rich L hL)
  have support : 2 * D.card ≤ K.card + ∑ L ∈ K, (onLine D L).card.choose 2 := calc
    _ ≤ ∑ L ∈ K, (onLine D L).card := incidences
    _ ≤ ∑ L ∈ K, (1 + (onLine D L).card.choose 2) := by
      apply Finset.sum_le_sum
      intro L hL
      have ha : 2 ≤ (onLine B L).card := anchors_at_least_two hL
      have both := combined_load sub no5 hL
      have hd : (onLine D L).card ≤ 2 := by change (onLine B L).card + (onLine D L).card ≤ 4 at both; omega
      generalize (onLine D L).card = j at hd ⊢
      interval_cases j <;> decide
    _ = _ := by rw [Finset.sum_add_distrib]; simp
  change 3 * A.card + 2 * D.card ≤ D.card.choose 2 + K.card
  omega

end Erdos101AnchorCapacity

#print axioms Erdos101AnchorCapacity.mem_generated
#print axioms Erdos101AnchorCapacity.weighted_anchor_capacity
#print axioms Erdos101AnchorCapacity.reserved_pairs
