import OMAReductions.R_Erdos101_erdos_101_R6

/-! Exact point-line duality with a cap on parallel classes. -/

namespace Erdos101BoundedDuality

open EuclideanGeometry Finset
open scoped Classical
open OMA.R_Erdos101_erdos_101_R6 (r2_ext lineMap_coord four_lines_finite)

def incident (q a : ℝ²) : Prop := q 1 = a 0*q 0-a 1

def ParallelCap (A : Finset ℝ²) : Prop :=
  ∀ x : ℝ, (A.filter fun a => a 0=x).card ≤ 4

def ConcurrencyCap (A : Finset ℝ²) : Prop :=
  ∀ q : ℝ², (A.filter (incident q)).card ≤ 4

noncomputable def verticalLine (x : ℝ) : AffineSubspace ℝ ℝ² :=
  line[ℝ,!₂[x,0],!₂[x,1]]

noncomputable def lineOf (q : ℝ²) : AffineSubspace ℝ ℝ² :=
  line[ℝ,!₂[0,-q 1],!₂[1,q 0-q 1]]

theorem mem_verticalLine (x : ℝ) (a : ℝ²) :
    a∈verticalLine x ↔ a 0=x := by
  rw [verticalLine,mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t,ht⟩
    have hX := congrArg (fun z : ℝ² => z 0) ht
    rw [lineMap_coord] at hX
    change t*(x-x)+x=a 0 at hX
    linarith
  · intro hx
    refine ⟨a 1,r2_ext ?_ ?_⟩
    · rw [lineMap_coord]
      change a 1*(x-x)+x=a 0
      linarith
    · rw [lineMap_coord]
      change a 1*(1-0)+0=a 1
      ring

theorem mem_lineOf (q a : ℝ²) : a ∈ lineOf q ↔ incident q a := by
  rw [lineOf,mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t,ht⟩
    have hX := congrArg (fun z : ℝ² => z 0) ht
    have hY := congrArg (fun z : ℝ² => z 1) ht
    rw [lineMap_coord] at hX hY
    change t*(1-0)+0=a 0 at hX
    change t*((q 0-q 1)-(-q 1))+(-q 1)=a 1 at hY
    have hEq : t=a 0 := by linarith
    rw [hEq] at hY
    unfold incident
    linear_combination -hY
  · intro hi
    change q 1 = a 0*q 0-a 1 at hi
    refine ⟨a 0,r2_ext ?_ ?_⟩
    · rw [lineMap_coord]
      change a 0*(1-0)+0=a 0
      ring
    · rw [lineMap_coord]
      change a 0*((q 0-q 1)-(-q 1))+(-q 1)=a 1
      linear_combination -hi

private theorem line_collinear (a b : ℝ²) : Collinear ℝ (line[ℝ,a,b] : Set ℝ²) := by
  rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ a b)]
  refine ⟨b -ᵥ a,fun z hz => ?_⟩
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  exact ⟨t,by rw [←ht,AffineMap.lineMap_apply]⟩

private theorem collinear_subset_card_le_four {A T : Finset ℝ²}
    (h : NonCollinearFor 5 (A : Set ℝ²)) (hTA : T ⊆ A)
    (hCol : Collinear ℝ (T : Set ℝ²)) : T.card ≤ 4 := by
  by_contra! hh
  obtain ⟨U,hUT,hU⟩ := Finset.exists_subset_card_eq (show 5 ≤ T.card by omega)
  exact h (U : Set ℝ²) (Finset.coe_subset.mpr (hUT.trans hTA)) U.finite_toSet
    (by rw [Set.ncard_coe_finset,hU]) (hCol.subset (Finset.coe_subset.mpr hUT))

theorem parallel_of_noncollinear {A : Finset ℝ²}
    (h : NonCollinearFor 5 (A : Set ℝ²)) : ParallelCap A := by
  intro x
  apply collinear_subset_card_le_four h (Finset.filter_subset _ _)
  apply (line_collinear !₂[x,0] !₂[x,1]).subset
  intro a ha
  exact (mem_verticalLine x a).mpr (Finset.mem_filter.mp ha).2

theorem parallel_mono {A B : Finset ℝ²} (hBA : B ⊆ A) (h : ParallelCap A) :
    ParallelCap B :=
  fun x => (card_le_card (filter_subset_filter _ hBA)).trans (h x)

theorem concurrency_mono {A B : Finset ℝ²} (hBA : B ⊆ A) (h : ConcurrencyCap A) :
    ConcurrencyCap B :=
  fun q => (card_le_card (filter_subset_filter _ hBA)).trans (h q)

private theorem nonvertical_chart {a b : ℝ²} (hab : a 0≠b 0) :
    ∃ q, a∈lineOf q ∧ b∈lineOf q := by
  let m := (b 1-a 1)/(b 0-a 0)
  let q : ℝ² := !₂[m,a 0*m-a 1]
  refine ⟨q,(mem_lineOf q a).mpr rfl,(mem_lineOf q b).mpr ?_⟩
  change a 0*m-a 1=b 0*m-b 1
  have hm : m*(b 0-a 0)=b 1-a 1 :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hab.symm)
  linear_combination -hm

/-- The concurrency and slope caps together recover primal no-five collinearity. -/
theorem noncollinear_of_caps {A : Finset ℝ²}
    (hPar : ParallelCap A) (hConc : ConcurrencyCap A) :
    NonCollinearFor 5 (A : Set ℝ²) := by
  intro W hWA hFin hW hCol
  let U := hFin.toFinset
  have hCard : U.card=5 := (Set.ncard_eq_toFinset_card W hFin).symm.trans hW
  obtain ⟨a,b,ha,hb,hab⟩ := (Finset.one_lt_card_iff.mp (show 1 < U.card by omega))
  have hSpan (p : ℝ²) (hp : p ∈ U) : p ∈ line[ℝ,a,b] :=
    hCol.mem_affineSpan_of_mem_of_ne (hFin.mem_toFinset.mp ha) (hFin.mem_toFinset.mp hb)
      (hFin.mem_toFinset.mp hp) hab
  have hFail {T : Finset ℝ²} (hU : U ⊆ T) (hT : T.card ≤ 4) : False := by
    have hBound := (card_le_card hU).trans hT
    omega
  by_cases hx : a 0=b 0
  · have hV : line[ℝ,a,b] ≤ verticalLine (a 0) := affineSpan_pair_le_of_mem_of_mem
      ((mem_verticalLine _ _).mpr rfl) ((mem_verticalLine _ _).mpr hx.symm)
    apply hFail _ (hPar (a 0))
    intro p hp
    exact Finset.mem_filter.mpr
      ⟨hWA (hFin.mem_toFinset.mp hp),(mem_verticalLine _ _).mp (hV (hSpan p hp))⟩
  · obtain ⟨q,haQ,hbQ⟩ := nonvertical_chart hx
    have hV := affineSpan_pair_le_of_mem_of_mem haQ hbQ
    apply hFail _ (hConc q)
    intro p hp
    exact Finset.mem_filter.mpr
      ⟨hWA (hFin.mem_toFinset.mp hp),(mem_lineOf _ _).mp (hV (hSpan p hp))⟩

theorem caps_iff_noncollinear (A : Finset ℝ²) :
    (ParallelCap A ∧ ConcurrencyCap A) ↔ NonCollinearFor 5 (A : Set ℝ²) := by
  constructor
  · rintro ⟨hp,hc⟩
    exact noncollinear_of_caps hp hc
  · intro h
    exact ⟨parallel_of_noncollinear h, OMA.R_Erdos101_erdos_101_R6.dual_concurrency_le_four h⟩

theorem lineOf_injective : Function.Injective lineOf := by
  intro q r h
  have h0 : (!₂[0,-q 1] : ℝ²) ∈ lineOf r := h ▸ left_mem_affineSpan_pair ℝ _ _
  have h1 : (!₂[1,q 0-q 1] : ℝ²) ∈ lineOf r := h ▸ right_mem_affineSpan_pair ℝ _ _
  have he0 := (mem_lineOf _ _).mp h0
  have he1 := (mem_lineOf _ _).mp h1
  change r 1=0*r 0-(-q 1) at he0
  change r 1=1*r 0-(q 0-q 1) at he1
  exact r2_ext (by linarith) (by linarith)

theorem lineOf_rich {A : Finset ℝ²} {q : ℝ²} (h : (A.filter (incident q)).card=4) :
    lineOf q ∈ linesWithPointsFor 4 (A : Set ℝ²) := by
  let T := A.filter (incident q)
  have hT : T.card=4 := h
  obtain ⟨a,b,ha,hb,hab⟩ := Finset.one_lt_card_iff.mp (show 1<T.card by omega)
  obtain ⟨haA,haQ⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbA,hbQ⟩ := Finset.mem_filter.mp hb
  have hLine := affineSpan_pair_eq_of_mem_of_mem_of_ne
    ((mem_lineOf q a).mpr haQ) ((mem_lineOf q b).mpr hbQ) hab
  refine ⟨⟨a,haA,b,hbA,hab,hLine⟩,?_⟩
  have hSet : (T : Set ℝ²) = (lineOf q : Set ℝ²) ∩ (A : Set ℝ²) := by
    ext p
    simp [T,mem_lineOf,and_comm]
  rw [←hSet,Set.ncard_coe_finset]
  exact h

private theorem lineOf_nonvertical (q : ℝ²) :
    ¬ ∀ a ∈ lineOf q, ∀ b ∈ lineOf q, a 0=b 0 := by
  intro h
  have h0 : (!₂[0,-q 1] : ℝ²) ∈ lineOf q := left_mem_affineSpan_pair ℝ _ _
  have h1 : (!₂[1,q 0-q 1] : ℝ²) ∈ lineOf q := right_mem_affineSpan_pair ℝ _ _
  have hEq := h _ h0 _ h1
  exact zero_ne_one hEq

/-- The fourfold vertices correspond exactly to the nonvertical rich lines. -/
theorem dual_incidence_bijection (A : Finset ℝ²) :
    Set.BijOn lineOf {q | (A.filter (incident q)).card=4}
      {L | L ∈ linesWithPointsFor 4 (A : Set ℝ²) ∧
        ¬ ∀ a ∈ L, ∀ b ∈ L, a 0=b 0} := by
  refine ⟨fun q hq => ⟨lineOf_rich hq,lineOf_nonvertical q⟩,lineOf_injective.injOn,?_⟩
  intro L hL
  obtain ⟨hRich,hNotVert⟩ := hL
  push Not at hNotVert
  obtain ⟨a,ha,b,hb,hDifferent⟩ := hNotVert
  have hab : a≠b := fun h => hDifferent (congrArg (fun z : ℝ² => z 0) h)
  obtain ⟨q,haQ,hbQ⟩ := nonvertical_chart hDifferent
  have hPrimal := OMA.R_Erdos101_erdos_101_R6.line_through hRich ha hb hab
  have hDual : line[ℝ,a,b]=lineOf q := affineSpan_pair_eq_of_mem_of_mem_of_ne haQ hbQ hab
  have hEq : lineOf q=L := hDual.symm.trans hPrimal
  refine ⟨q,?_,hEq⟩
  change (A.filter (incident q)).card=4
  have hFin : A.filter (incident q)=A.filter (fun p => p∈L) := by
    apply filter_congr
    intro p _
    rw [←mem_lineOf,hEq]
  rw [hFin]
  exact OMA.R_Erdos101_erdos_101_R6.four_points hRich

/-- Every marked fourfold vertex gives a different primal four-point line. -/
theorem dual_count_le_rich_lines (A Q : Finset ℝ²)
    (h : ∀ q ∈ Q, (A.filter (incident q)).card=4) :
    Q.card ≤ (linesWithPointsFor 4 (A : Set ℝ²)).ncard := by
  rw [Set.ncard_eq_toFinset_card _ (four_lines_finite A)]
  apply card_le_card_of_injOn lineOf
  · intro q hq
    exact (four_lines_finite A).mem_toFinset.mpr (lineOf_rich (h q hq))
  · exact lineOf_injective.injOn

#print axioms Erdos101BoundedDuality.caps_iff_noncollinear
#print axioms Erdos101BoundedDuality.dual_count_le_rich_lines
#print axioms Erdos101BoundedDuality.dual_incidence_bijection

end Erdos101BoundedDuality
