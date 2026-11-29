import FormalConjectures.ErdosProblems.«101»

/-! Add a point on a prescribed line while avoiding every other line
already determined by the finite point set. -/

namespace Erdos101RichGraphs

open Finset
open scoped EuclideanGeometry

abbrev Point := ℝ²
abbrev PlaneLine := AffineSubspace ℝ Point

def ProperLine (L : PlaneLine) : Prop :=
  ∃ a b : Point, a ≠ b ∧ line[ℝ,a,b] = L

noncomputable def linePoints (S : Finset Point) (L : PlaneLine) : Finset Point := by
  classical
  exact S.filter (fun x => x∈L)

noncomputable abbrev lineCount (S : Finset Point) (L : PlaneLine) : ℕ := (linePoints S L).card

theorem mem_linePoints {S : Finset Point} {L : PlaneLine} {x : Point} :
    x∈linePoints S L ↔ x∈S ∧ x∈L := by
  classical
  unfold linePoints
  exact mem_filter

theorem linePoints_mono {S T : Finset Point} (h : S ⊆ T) (L : PlaneLine) :
    linePoints S L ⊆ linePoints T L :=
  fun _ hx => mem_linePoints.mpr ⟨h (mem_linePoints.mp hx).1,(mem_linePoints.mp hx).2⟩

theorem lineCount_mono {S T : Finset Point} (h : S ⊆ T) (L : PlaneLine) :
    lineCount S L ≤ lineCount T L := card_le_card (linePoints_mono h L)

private theorem line_of_pair {K : PlaneLine} (hK : ProperLine K) {a b : Point}
    (ha : a∈K) (hb : b∈K) (hab : a≠b) : line[ℝ,a,b] = K := by
  obtain ⟨p,q,_,rfl⟩ := hK
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hab

private theorem intersection_subsingleton {K L : PlaneLine} (hK : ProperLine K)
    (hL : ProperLine L) (hne : K≠L) : ((K : Set Point) ∩ (L : Set Point)).Subsingleton := by
  intro a ha b hb
  by_contra hab
  exact hne ((line_of_pair hK ha.1 hb.1 hab).symm.trans (line_of_pair hL ha.2 hb.2 hab))

private theorem line_infinite {L : PlaneLine} (hL : ProperLine L) : (L : Set Point).Infinite := by
  obtain ⟨a,b,hab,rfl⟩ := hL
  refine (Set.infinite_range_of_injective (AffineMap.lineMap_injective (k:=ℝ) hab)).mono ?_
  rintro _ ⟨c,rfl⟩
  exact AffineMap.lineMap_mem_affineSpan_pair c a b

/-- Every other line with at least two old points can be avoided. -/
theorem fresh_witness (S : Finset Point) {L : PlaneLine} (hL : ProperLine L) :
    ∃ x : Point, x∉S ∧ x∈L ∧
      ∀ K : PlaneLine, ProperLine K → K≠L → 2 ≤ lineCount S K → x∉K := by
  classical
  let pairs := (S.product S).filter (fun z => z.1≠z.2)
  let lines : Finset PlaneLine := pairs.image (fun z => line[ℝ,z.1,z.2])
  let banned : Set Point := ⋃ K∈(↑(lines.erase L) : Set PlaneLine), (K : Set Point) ∩ (L : Set Point)
  have hBan : banned.Finite := by
    apply (lines.erase L).finite_toSet.biUnion
    intro K hK
    have ⟨hne,hmem⟩ := mem_erase.mp (show K∈lines.erase L from hK)
    obtain ⟨⟨a,b⟩, hP, rfl⟩ := mem_image.mp hmem
    have hab : a≠b := (mem_filter.mp hP).2
    exact (intersection_subsingleton ⟨a,b,hab,rfl⟩ hL hne).finite
  obtain ⟨x,hxL,hxBan⟩ := (line_infinite hL).sdiff (S.finite_toSet.union hBan) |>.nonempty
  refine ⟨x,fun hx => hxBan (Or.inl hx),hxL,?_⟩
  intro K hK hne hC hxK
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hC
  have ha' := mem_linePoints.mp ha
  have hb' := mem_linePoints.mp hb
  have hpair : (a,b)∈pairs := mem_filter.mpr ⟨mem_product.mpr ⟨ha'.1,hb'.1⟩,hab⟩
  have hmem : K∈lines.erase L :=
    mem_erase.mpr ⟨hne,mem_image.mpr ⟨(a,b),hpair,line_of_pair hK ha'.2 hb'.2 hab⟩⟩
  exact hxBan (Or.inr (Set.mem_iUnion₂.mpr ⟨K,hmem,hxK,hxL⟩))

theorem lineCount_insert_hit {S : Finset Point} {L : PlaneLine} {x : Point}
    (hx : x∉S) (hL : x∈L) : lineCount (insert x S) L = lineCount S L + 1 := by
  classical
  have he : linePoints (insert x S) L = insert x (linePoints S L) := by
    ext t
    simp only [mem_linePoints,mem_insert]
    constructor
    · rintro ⟨rfl | ht,h⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨ht,h⟩
    · rintro (rfl | ⟨ht,h⟩)
      · exact ⟨Or.inl rfl,hL⟩
      · exact ⟨Or.inr ht,h⟩
  change (linePoints (insert x S) L).card = _
  rw [he,card_insert_of_notMem (fun h => hx (mem_linePoints.mp h).1)]

theorem lineCount_insert_miss {S : Finset Point} {L : PlaneLine} {x : Point}
    (hL : x∉L) : lineCount (insert x S) L = lineCount S L := by
  classical
  have he : linePoints (insert x S) L = linePoints S L := by
    ext t
    simp only [mem_linePoints,mem_insert]
    constructor
    · rintro ⟨rfl | ht,h⟩
      · exact (hL h).elim
      · exact ⟨ht,h⟩
    · rintro ⟨ht,h⟩
      exact ⟨Or.inr ht,h⟩
  exact congrArg Finset.card he

/-- A witness prescribed for one line preserves each other line that
already has two points and cannot create a collinear triple elsewhere. -/
theorem other_line_count {S : Finset Point} {L : PlaneLine} {x : Point}
    (hx : x∉S)
    (hOld : ∀ K : PlaneLine, ProperLine K → K≠L → 2 ≤ lineCount S K → x∉K)
    {K : PlaneLine} (hK : ProperLine K) (hne : K≠L) :
    lineCount (insert x S) K ≤ max 2 (lineCount S K) := by
  classical
  by_cases h : x ∈ K
  · have : ¬ 2 ≤ lineCount S K := fun hc => hOld K hK hne hc h
    rw [lineCount_insert_hit hx h]
    exact (show lineCount S K+1 ≤ 2 by omega).trans (le_max_left _ _)
  · rw [lineCount_insert_miss h]
    exact le_max_right _ _

#print axioms fresh_witness
#print axioms lineCount_insert_hit
#print axioms lineCount_insert_miss
#print axioms other_line_count

end Erdos101RichGraphs
