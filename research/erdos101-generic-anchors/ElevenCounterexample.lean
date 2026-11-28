import ElevenConstruction
import ElevenIndependent
import IndependentReals
import PlaneLines

/-! Eleven-local independence does not force every four-point line to be an anchor secant. -/

namespace Erdos101ElevenAbscissae

open Finset EuclideanGeometry

namespace FourIntersections

def anchor (P : FourIntersections) (w : Fin 4 × Fin 4) : ℝ² :=
  parabola (P.label w.1 w.2)

def meeting (P : FourIntersections) (g : Fin 4) : ℝ² :=
  planarPoint (P.abscissa g) (P.ordinate g)

noncomputable def anchors (P : FourIntersections) : Finset ℝ² := by
  classical
  exact univ.image P.anchor

noncomputable def meetings (P : FourIntersections) : Finset ℝ² := by
  classical
  exact univ.image P.meeting

noncomputable def commonLine (P : FourIntersections) : AffineSubspace ℝ ℝ² :=
  line[ℝ,P.meeting 0,P.meeting 1]

private theorem anchor_injective (P : FourIntersections) : Function.Injective P.anchor :=
  parabola_injective.comp P.label_injective

private theorem meeting_injective (P : FourIntersections) : Function.Injective P.meeting := by
  intro g h he
  apply P.abscissa_injective
  simpa only [meeting,planarPoint_x] using congrArg (fun x : ℝ² => x.ofLp 0) he

private theorem anchor_mem (P : FourIntersections) (w : Fin 4 × Fin 4) : P.anchor w ∈ P.anchors := by
  classical
  exact mem_image.mpr ⟨w,mem_univ _,rfl⟩

private theorem meeting_mem (P : FourIntersections) (g : Fin 4) : P.meeting g ∈ P.meetings := by
  classical
  exact mem_image.mpr ⟨g,mem_univ _,rfl⟩

private theorem on_commonLine_iff (P : FourIntersections) (p : ℝ²) :
    p ∈ P.commonLine ↔ p.ofLp 1=P.slope*p.ofLp 0+P.intercept :=
  graph_line_iff (P.abscissa_injective.ne (by decide : (0:Fin 4) ≠ 1)) p

private theorem anchor_off_commonLine (P : FourIntersections) {p : ℝ²}
    (hp : p ∈ P.anchors) : p ∉ P.commonLine := by
  classical
  obtain ⟨⟨g,i⟩,_,rfl⟩ := mem_image.mp hp
  intro h
  exact P.anchor_off_line g i (by
    simpa only [anchor,parabola,planarPoint_x,planarPoint_y] using (P.on_commonLine_iff _).mp h)

private theorem meeting_on_commonLine (P : FourIntersections) {p : ℝ²}
    (hp : p ∈ P.meetings) : p ∈ P.commonLine := by
  classical
  obtain ⟨g,_,rfl⟩ := mem_image.mp hp
  rw [P.on_commonLine_iff]
  simp only [meeting,ordinate,planarPoint_x,planarPoint_y]

private theorem anchors_card (P : FourIntersections) : P.anchors.card=16 := by
  classical
  rw [anchors,card_image_of_injective _ P.anchor_injective]
  simp

private theorem meetings_card (P : FourIntersections) : P.meetings.card=4 := by
  classical
  rw [meetings,card_image_of_injective _ P.meeting_injective]
  simp

theorem generated_by_anchors (P : FourIntersections) : ∀ p ∈ P.anchors ∪ P.meetings,
    p ∈ P.anchors ∨ ∃ a ∈ P.anchors, ∃ b ∈ P.anchors, ∃ c ∈ P.anchors, ∃ d ∈ P.anchors,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
      p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d] := by
  classical
  intro p hp
  rcases mem_union.mp hp with hp | hp
  · exact Or.inl hp
  right
  obtain ⟨g,_,rfl⟩ := mem_image.mp hp
  have hDist {i j : Fin 4} (hne : i ≠ j) : P.label g i ≠ P.label g j := by
    intro he
    have hh : (g,i)=(g,j) := P.label_injective he
    exact hne (congrArg Prod.snd hh)
  have hab := hDist (by decide : (0:Fin 4) ≠ 1)
  have hcd := hDist (by decide : (2:Fin 4) ≠ 3)
  have hThird : P.anchor (g,2) ∉ line[ℝ,P.anchor (g,0),P.anchor (g,1)] :=
    third_parabola_off_secant hab
      (hDist (by decide : (2:Fin 4) ≠ 0)) (hDist (by decide : (2:Fin 4) ≠ 1))
  have hDifferent : line[ℝ,P.anchor (g,0),P.anchor (g,1)] ≠
      line[ℝ,P.anchor (g,2),P.anchor (g,3)] := by
    intro he
    apply hThird
    rw [he]
    exact left_mem_affineSpan_pair _ _ _
  refine ⟨P.anchor (g,0),P.anchor_mem _, P.anchor (g,1),P.anchor_mem _,
    P.anchor (g,2),P.anchor_mem _,P.anchor (g,3),P.anchor_mem _,
    parabola_injective.ne hab,parabola_injective.ne hcd,hDifferent,?_,?_⟩
  · exact (parabola_secant_iff hab _).mpr (P.on_first g)
  · exact (parabola_secant_iff hcd _).mpr (P.on_second g)

theorem no_five_collinear (P : FourIntersections) :
    NonCollinearFor 5 ((P.anchors ∪ P.meetings : Finset ℝ²) : Set ℝ²) := by
  classical
  intro S hSub hFinite hSize hCol
  let F := hFinite.toFinset
  have hF : (F : Set ℝ²) = S := hFinite.coe_toFinset
  have hCard : F.card=5 := (Set.ncard_eq_toFinset_card S hFinite).symm.trans hSize
  have hFSub : F ⊆ P.anchors ∪ P.meetings := by
    intro p hp
    apply hSub
    rw [← hF]
    exact hp
  have hBSub : ((F ∩ P.anchors : Finset ℝ²) : Set ℝ²) ⊆ S := by
    intro p hp
    rw [← hF]
    exact (mem_inter.mp hp).1
  have hBCard : (F ∩ P.anchors).card ≤ 2 := by
    apply collinear_parabola_card_le_two _ (hCol.subset hBSub)
    intro p hp
    obtain ⟨w,_,rfl⟩ := mem_image.mp (mem_inter.mp hp).2
    exact ⟨P.label w.1 w.2,rfl⟩
  have hSplit : (F ∩ P.anchors) ∪ (F ∩ P.meetings) = F := by
    ext p
    constructor
    · intro hp
      rcases mem_union.mp hp with hp | hp
      · exact (mem_inter.mp hp).1
      · exact (mem_inter.mp hp).1
    · intro hp
      rcases mem_union.mp (hFSub hp) with hpB | hpM
      · exact mem_union_left _ (mem_inter.mpr ⟨hp,hpB⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hp,hpM⟩)
  have hSum := card_union_le (F ∩ P.anchors) (F ∩ P.meetings)
  rw [hSplit,hCard] at hSum
  obtain ⟨a,b,ha,hb,hab⟩ := one_lt_card_iff.mp (show 1 < (F ∩ P.meetings).card by omega)
  obtain ⟨g,_,rfl⟩ := mem_image.mp (mem_inter.mp ha).2
  obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_inter.mp hb).2
  have hgj : g ≠ j := fun he => hab (congrArg P.meeting he)
  have hAll : F ⊆ P.meetings := by
    intro p hp
    have hs (q : ℝ²) (hq : q ∈ F) : q ∈ S := by rw [← hF]; exact hq
    have hpLine := hCol.mem_affineSpan_of_mem_of_ne (hs _ (mem_inter.mp ha).1)
      (hs _ (mem_inter.mp hb).1) (hs _ hp) hab
    have hpCommon := (P.on_commonLine_iff p).mpr
      ((graph_line_iff (P.abscissa_injective.ne hgj) p).mp hpLine)
    exact (mem_union.mp (hFSub hp)).resolve_left fun hpB => P.anchor_off_commonLine hpB hpCommon
  have hM := card_le_card hAll
  rw [P.meetings_card,hCard] at hM
  omega

theorem commonLine_has_four (P : FourIntersections) :
    P.commonLine ∈ linesWithPointsFor 4 ((P.anchors ∪ P.meetings : Finset ℝ²) : Set ℝ²) := by
  classical
  refine ⟨⟨P.meeting 0,mem_union_right _ (P.meeting_mem 0),
    P.meeting 1,mem_union_right _ (P.meeting_mem 1),
    P.meeting_injective.ne (by decide),rfl⟩,?_⟩
  have he : (↑P.commonLine : Set ℝ²) ∩ ((P.anchors ∪ P.meetings : Finset ℝ²) : Set ℝ²) =
      (P.meetings : Set ℝ²) := by
    ext p
    constructor
    · rintro ⟨hpLine,hp⟩
      exact (mem_union.mp hp).resolve_left fun hpB => P.anchor_off_commonLine hpB hpLine
    · intro hp
      exact ⟨P.meeting_on_commonLine hp,mem_union_right _ hp⟩
  rw [he,Set.ncard_coe_finset,P.meetings_card]

theorem commonLine_is_no_secant (P : FourIntersections) {a b : ℝ²} (ha : a ∈ P.anchors) :
    P.commonLine ≠ line[ℝ,a,b] := by
  intro h
  apply P.anchor_off_commonLine ha
  rw [h]
  exact left_mem_affineSpan_pair _ _ _

theorem anchor_abscissae_locally_independent
    (P : FourIntersections) (hFree : AlgebraicIndependent ℚ P.freeParameters)
    (A : Finset ℝ²) (hA : A ⊆ P.anchors) (hSize : A.card ≤ 11) :
    AlgebraicIndependent ℚ (fun a : ↥A => a.val.ofLp 0) := by
  classical
  let indices := (univ : Finset (Fin 4 × Fin 4)).filter fun i => P.anchor i ∈ A
  have hImage : indices.image P.anchor = A := by
    ext p
    constructor
    · intro hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp hi).2
    · intro hp
      obtain ⟨i,_,rfl⟩ := mem_image.mp (hA hp)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩
  have hIndexCard : indices.card ≤ 11 := by
    rw [← hImage,card_image_of_injective _ P.anchor_injective] at hSize
    exact hSize
  have hChoose (a : ↥A) : ∃ i : ↥indices, P.anchor i.val=a.val := by
    have ha : a.val ∈ indices.image P.anchor :=
      (congrArg (fun U : Finset ℝ² => a.val ∈ U) hImage).mpr a.property
    obtain ⟨i,hi,he⟩ := mem_image.mp ha
    exact ⟨⟨i,hi⟩,he⟩
  choose code hCode using hChoose
  have hCodeInj : Function.Injective code := by
    intro a b h
    apply Subtype.ext
    rw [← hCode a,← hCode b,h]
  have hCompose : (fun i : ↥indices => P.label i.val.1 i.val.2) ∘ code =
      (fun a : ↥A => a.val.ofLp 0) := by
    funext a
    simpa only [Function.comp_apply,anchor,parabola,planarPoint_x] using
      congrArg (fun x : ℝ² => x.ofLp 0) (hCode a)
  rw [← hCompose]
  exact (P.locally_independent hFree indices hIndexCard).comp code hCodeInj

end FourIntersections

/-- A 20-point set generated by 16 parabola anchors has no five collinear
points, but has a four-point line avoiding the anchors. Every subset of
at most eleven anchor abscissae is algebraically independent. -/
theorem exists_eleven_independent_four_point_line :
    ∃ T B : Finset ℝ², ∃ L : AffineSubspace ℝ ℝ²,
      T.card=20 ∧ B.card=16 ∧ B ⊆ T ∧ NonCollinearFor 5 (T : Set ℝ²) ∧
      (∀ b ∈ B, b.ofLp 1=(b.ofLp 0)^2) ∧
      (∀ A : Finset ℝ², A ⊆ B → A.card ≤ 11 →
        AlgebraicIndependent ℚ (fun a : ↥A => a.val.ofLp 0)) ∧
      (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) ∧
      L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∀ a ∈ B, a ∉ L) := by
  classical
  obtain ⟨v,hv⟩ := exists_independent_reals ParameterIndex
  let P := construction v hv
  have hFree : AlgebraicIndependent ℚ P.freeParameters := by
    rw [construction_free_parameters]
    exact hv
  have hd : Disjoint P.anchors P.meetings := by
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    exact P.anchor_off_commonLine hp (P.meeting_on_commonLine hp')
  have hCard : (P.anchors ∪ P.meetings).card=20 := by
    rw [card_union_of_disjoint hd,P.anchors_card,P.meetings_card]
  refine ⟨P.anchors ∪ P.meetings,P.anchors,P.commonLine,hCard,P.anchors_card,
    subset_union_left,P.no_five_collinear,?_,P.anchor_abscissae_locally_independent hFree,
    P.generated_by_anchors,P.commonLine_has_four,fun _ hp => P.anchor_off_commonLine hp⟩
  intro b hb
  obtain ⟨w,_,rfl⟩ := mem_image.mp hb
  rfl

#print axioms exists_eleven_independent_four_point_line

end Erdos101ElevenAbscissae
