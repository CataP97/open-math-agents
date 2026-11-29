import RealizeLines

/-! The rich edges and triangles on the anchors are exactly those
of the prescribed finite graph. -/

namespace Erdos101RichGraphs

open Finset EuclideanGeometry
open scoped Classical

private noncomputable def edgeLine (e : Finset Point) : PlaneLine := affineSpan ℝ (e : Set Point)

private theorem edge_line_mem {A e : Finset Point}
    (hBase : ∀ L, ProperLine L → lineCount A L ≤ 2) (he : e∈A.powersetCard 2) :
    ProperLine (edgeLine e) ∧ linePoints A (edgeLine e) = e := by
  have ⟨hSub,hCard⟩ := mem_powersetCard.mp he
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hCard
  have heq : edgeLine {a,b} = line[ℝ,a,b] := by simp [edgeLine]
  have hLine : ProperLine (edgeLine {a,b}) := ⟨a,b,hab,heq.symm⟩
  refine ⟨hLine,(eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro x hx
    exact mem_linePoints.mpr ⟨hSub hx,subset_affineSpan ℝ _ (show x ∈ ({a,b} : Finset Point) from hx)⟩
  · change lineCount A (edgeLine {a,b}) ≤ ({a,b} : Finset Point).card
    rw [card_pair_eq_two_iff.mpr hab]
    exact hBase _ hLine

private theorem collinear_of_subset_line {s : Set Point} {L : PlaneLine}
    (hL : ProperLine L) (hs : s ⊆ (L : Set Point)) : Collinear ℝ s := by
  obtain ⟨a,b,_,rfl⟩ := hL
  refine (collinear_iff_exists_forall_eq_smul_vadd (k:=ℝ) s).mpr ⟨a,b -ᵥ a,?_⟩
  intro x hx
  obtain ⟨r,hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hs hx)
  exact ⟨r,by rw [←hr,AffineMap.lineMap_apply]⟩

/-- Exactly the triples counted in the registered rich-triangle step. -/
noncomputable def richTriangles (S : Finset Point) : Finset (Finset Point) :=
  (S.powersetCard 3).filter (fun s => ¬Collinear ℝ (s : Set Point) ∧
    ∀ a∈s, ∀ b∈s, a≠b → line[ℝ,a,b] ∈ linesWithPointsFor 4 (S : Set Point))

noncomputable def graphTriangles (A : Finset Point) (G : Finset (Finset Point)) : Finset (Finset Point) :=
  (A.powersetCard 3).filter (fun s => ∀ a∈s, ∀ b∈s, a≠b → {a,b}∈G)

private theorem rich_triangle_anchors {A S : Finset Point} {E : Finset PlaneLine}
    (hLines : linesWithPointsFor 4 (S : Set Point) = (E : Set PlaneLine))
    (hTargets : ∀ L∈E, ProperLine L)
    (hUnique : ∀ x∈S, x∉A → ∃! L : PlaneLine, L∈E ∧ x∈L)
    {s : Finset Point} (hs : s∈richTriangles S) : s ⊆ A := by
  obtain ⟨hSize,hNotCol,hEdge⟩ := mem_filter.mp hs
  have hSub := (mem_powersetCard.mp hSize).1
  intro x hx
  by_contra hxA
  obtain ⟨L,⟨hLE,hxL⟩,hUniqueL⟩ := hUnique x (hSub hx) hxA
  have hsL : (s : Set Point) ⊆ (L : Set Point) := by
    intro y hy
    rcases eq_or_ne y x with rfl | hne
    · exact hxL
    have hLine : line[ℝ,x,y]∈E := by
      have h := hEdge x hx y hy hne.symm
      rw [hLines] at h
      exact h
    have he := hUniqueL _ ⟨hLine,left_mem_affineSpan_pair _ _ _⟩
    rw [←he]
    exact right_mem_affineSpan_pair _ _ _
  exact hNotCol (collinear_of_subset_line (hTargets L hLE) hsL)

/-- Any graph on a set of anchors in general position is realized by
four-point lines. The final point set has two additional points per edge.
All noncollinear rich triangles are anchor triangles of the input graph. -/
theorem realize_anchor_graph (A : Finset Point) (G : Finset (Finset Point))
    (hA : ∀ L, ProperLine L → lineCount A L ≤ 2) (hG : G ⊆ A.powersetCard 2) :
    ∃ S : Finset Point, A ⊆ S ∧ NonCollinearFor 5 (S : Set Point) ∧
      S.card = A.card+2*G.card ∧ (linesWithPointsFor 4 (S : Set Point)).ncard=G.card ∧
      (∀ a∈A, ∀ b∈A, a≠b →
        (line[ℝ,a,b]∈linesWithPointsFor 4 (S : Set Point) ↔ {a,b}∈G)) ∧
      richTriangles S = graphTriangles A G := by
  classical
  let E := G.image edgeLine
  have hGeom (e : Finset Point) (he : e∈G) := edge_line_mem hA (hG he)
  have hTargets (L : PlaneLine) (hL : L∈E) : ProperLine L ∧ lineCount A L=2 := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hL
    obtain ⟨hLine,hPoint⟩ := hGeom e he
    refine ⟨hLine,?_⟩
    change (linePoints A (edgeLine e)).card=2
    rw [hPoint]
    exact (mem_powersetCard.mp (hG he)).2
  have hInj : Set.InjOn edgeLine (G : Set (Finset Point)) := by
    intro e he f hf h
    rw [←(hGeom e he).2,←(hGeom f hf).2,h]
  have hCard : E.card=G.card := card_image_of_injOn hInj
  obtain ⟨S,hAS,hSCard,hRich,hOther,hUnique⟩ := realize_lines A E hA hTargets
  have hNo5 : NonCollinearFor 5 (S : Set Point) := by
    apply nonCollinearFor_of_lineCount (by decide)
    intro L hL
    by_cases h : L∈E
    · rw [hRich L h]; decide
    · exact (hOther L hL h).trans_lt (by decide)
  have hLines := exact_four_point_lines (fun L hL => (hTargets L hL).1) hRich hOther
  have hPair (a : Point) (ha : a∈A) (b : Point) (hb : b∈A) (hn : a≠b) :
      line[ℝ,a,b]∈linesWithPointsFor 4 (S : Set Point) ↔ {a,b}∈G := by
    rw [hLines]
    have hS : ({a,b} : Finset Point)∈A.powersetCard 2 := mem_powersetCard.mpr
      ⟨by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro ha hb,
        card_pair_eq_two_iff.mpr hn⟩
    have hEq : edgeLine {a,b} = line[ℝ,a,b] := by simp [edgeLine]
    constructor
    · intro h
      obtain ⟨e,he,hLine⟩ := mem_image.mp (show line[ℝ,a,b]∈E from h)
      have heq := (hGeom e he).2
      rw [hLine,←hEq,(edge_line_mem hA hS).2] at heq
      exact heq.symm ▸ he
    · intro h
      exact mem_image.mpr ⟨{a,b},h,hEq⟩
  refine ⟨S,hAS,hNo5,hSCard.trans (congrArg (fun k => A.card+2*k) hCard),
    by rw [hLines,Set.ncard_coe_finset,hCard],hPair,?_⟩
  have hNo3 : NonCollinearFor 3 (A : Set Point) :=
    nonCollinearFor_of_lineCount (by decide) (fun L hL => (hA L hL).trans_lt (by decide))
  ext s
  constructor
  · intro hs
    obtain ⟨hSize,_,hEdge⟩ := mem_filter.mp hs
    have hSub := rich_triangle_anchors hLines (fun L hL => (hTargets L hL).1) hUnique hs
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hSub,(mem_powersetCard.mp hSize).2⟩,
      fun a ha b hb hne => (hPair a (hSub ha) b (hSub hb) hne).mp (hEdge a ha b hb hne)⟩
  · intro hs
    obtain ⟨hSize,hEdge⟩ := mem_filter.mp hs
    obtain ⟨hSub,hSize⟩ := mem_powersetCard.mp hSize
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hSub.trans hAS,hSize⟩,
      hNo3 (s : Set Point) (by simpa using hSub) s.finite_toSet (by simpa using hSize),
      fun a ha b hb hne => (hPair a (hSub ha) b (hSub hb) hne).mpr (hEdge a ha b hb hne)⟩

#print axioms rich_triangle_anchors
#print axioms realize_anchor_graph

end Erdos101RichGraphs
