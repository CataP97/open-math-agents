import AnchorCapacity

/-! The anchor budget and the two possible line sizes in the registered branch. -/

namespace Erdos101AnchorCapacity

open EuclideanGeometry
open scoped Classical

/-- Three distinct supported points yield three distinct unordered pairs on a line. -/
theorem triple_on_line {D : Finset Point} {p q r : Point} {L : PlaneLine}
    (hp : p ∈ D) (hq : q ∈ D) (hr : r ∈ D)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (shape : L = line[ℝ, p, q]) (rl : r ∈ L) : 3 ≤ (onLine D L).card := by
  have pl : p ∈ L := shape.symm ▸ left_mem_affineSpan_pair ℝ p q
  have ql : q ∈ L := shape.symm ▸ right_mem_affineSpan_pair ℝ p q
  have three : ({p,q,r} : Finset Point).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [pq,pr]), Finset.card_pair qr]
  rw [← three]
  apply Finset.card_le_card
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨mem_onLine.mpr ⟨hp,pl⟩,mem_onLine.mpr ⟨hq,ql⟩,mem_onLine.mpr ⟨hr,rl⟩⟩

/-- A dense family of generated triples forces a strict lower bound on the anchor budget. -/
theorem strict_density {W B : Finset Point} {A : Finset PlaneLine} {C : ℕ} {ρ : ℝ}
    (wpos : 0 < W.card) (bpos : 0 < B.card) (sub : B ⊆ W)
    (no5 : NonCollinearFor 5 (W : Set Point))
    (budget : (B.card : ℝ)^2 ≤ (C : ℝ) * W.card)
    (dense : ρ * (W.card : ℝ)^2 ≤ A.card)
    (lines : ∀ L ∈ A, ∃ p q : Point, L = line[ℝ,p,q])
    (rich : ∀ L ∈ A, 3 ≤ (onLine (generated W B) L).card) :
    24 * ρ < (C : ℝ)^2 := by
  let D := generated W B
  have upper := weighted_anchor_capacity sub no5
  have dc : D.card ≤ B.card.choose 2 := by change 2 * D.card + _ ≤ _ at upper; omega
  have pair : 3 * A.card ≤ D.card.choose 2 := calc
    _ = ∑ _L ∈ A, 3 := by simp [mul_comm]
    _ ≤ ∑ L ∈ A, (onLine D L).card.choose 2 := Finset.sum_le_sum fun L hL =>
      (show 3 = Nat.choose 3 2 by decide) ▸ Nat.choose_le_choose 2 (rich L hL)
    _ ≤ _ := pair_budget (S := D) lines
  have anchors : (2 : ℝ) * (B.card.choose 2 : ℝ) + B.card = (B.card : ℝ)^2 := by
    exact_mod_cast twice_choose_two B.card
  have support : (2 : ℝ) * (D.card.choose 2 : ℝ) + D.card = (D.card : ℝ)^2 := by
    exact_mod_cast twice_choose_two D.card
  have dcR : (D.card : ℝ) ≤ (B.card.choose 2 : ℝ) := by exact_mod_cast dc
  have bposR : (0 : ℝ) < B.card := by exact_mod_cast bpos
  have smaller : (2 : ℝ) * D.card < (C : ℝ) * W.card := calc
    _ ≤ (B.card : ℝ)^2 - B.card := by linarith
    _ < (B.card : ℝ)^2 := sub_lt_self _ bposR
    _ ≤ _ := budget
  have sq : ((2 : ℝ) * D.card)^2 < ((C : ℝ) * W.card)^2 := by
    apply sq_lt_sq' _ smaller
    linarith [Nat.cast_nonneg (α := ℝ) D.card]
  have pairR : (3 : ℝ) * A.card ≤ (D.card.choose 2 : ℝ) := by exact_mod_cast pair
  have wposR : (0 : ℝ) < W.card := by exact_mod_cast wpos
  apply (mul_lt_mul_iff_left₀ (sq_pos_of_pos wposR)).mp
  calc
    _ = 24 * (ρ * (W.card : ℝ)^2) := by ring
    _ ≤ 24 * A.card := mul_le_mul_of_nonneg_left dense (by norm_num)
    _ ≤ ((2 : ℝ) * D.card)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) D.card]
    _ < ((C : ℝ) * W.card)^2 := sq
    _ = _ := by ring

/-- Every dense family of triples retains at least half its density in one footprint size. -/
theorem three_or_four {W : Finset Point} {A : Finset PlaneLine} {ρ : ℝ}
    (no5 : NonCollinearFor 5 (W : Set Point))
    (dense : ρ * (W.card : ℝ)^2 ≤ A.card)
    (lines : ∀ L ∈ A, ∃ p q : Point, L = line[ℝ,p,q])
    (rich : ∀ L ∈ A, 3 ≤ (onLine W L).card) :
    (ρ * (W.card : ℝ)^2 ≤ 2 * ((A.filter (fun L => (onLine W L).card = 3)).card : ℝ)) ∨
    (ρ * (W.card : ℝ)^2 ≤ 2 * ((A.filter (fun L => (onLine W L).card = 4)).card : ℝ)) := by
  let A3 := A.filter (fun L => (onLine W L).card = 3)
  let A4 := A.filter (fun L => (onLine W L).card = 4)
  have disj : Disjoint A3 A4 := by
    apply Finset.disjoint_left.mpr
    intro L three four
    have t := (Finset.mem_filter.mp three).2
    have f := (Finset.mem_filter.mp four).2
    omega
  have cover : A3 ∪ A4 = A := by
    ext L
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
    · intro h
      have low := rich L h
      have high := line_load no5 (lines L h)
      rcases (show (onLine W L).card = 3 ∨ (onLine W L).card = 4 by omega) with t | f
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨h,t⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨h,f⟩))
  have parts : (A3.card : ℝ) + A4.card = A.card := by
    exact_mod_cast ((Finset.card_union_of_disjoint disj).symm.trans (congrArg Finset.card cover))
  change ρ * (W.card : ℝ)^2 ≤ 2 * A3.card ∨ ρ * (W.card : ℝ)^2 ≤ 2 * A4.card
  by_contra! contradict
  linarith [contradict.1,contradict.2]

end Erdos101AnchorCapacity

#print axioms Erdos101AnchorCapacity.triple_on_line
#print axioms Erdos101AnchorCapacity.strict_density
#print axioms Erdos101AnchorCapacity.three_or_four
