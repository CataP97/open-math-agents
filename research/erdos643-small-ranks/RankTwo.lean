import FormalConjectures.ErdosProblems.«643»
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

/-! The two-uniform repeated-union problem is exactly the four-cycle problem. -/

namespace Erdos643SmallRanks

open Finset SimpleGraph
open scoped SimpleGraph Sym2

variable {V : Type*} [DecidableEq V]

private def graphOfPairs (H : Finset (Finset V)) : SimpleGraph V where
  Adj a b := a ≠ b ∧ {a,b} ∈ H
  symm := ⟨by
    intro a b h
    exact ⟨h.1.symm,Finset.pair_comm a b ▸ h.2⟩⟩
  loopless := ⟨by
    intro a h
    exact h.1 rfl⟩

private theorem pair_eq_of_members {S : Finset V} {a b : V}
    (hS : S.card = 2) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    S = {a,b} := by
  symm
  apply eq_of_subset_of_card_le
  · intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact ha
    · exact hb
  · simp [hS,hab]

private theorem pair_from_member {S : Finset V} {a : V} (hS : S.card = 2) (ha : a ∈ S) :
    ∃ b, a ≠ b ∧ S = {a,b} := by
  have hCard : (S.erase a).card = 1 := by rw [Finset.card_erase_of_mem ha,hS]
  obtain ⟨b,hb⟩ := card_eq_one.mp hCard
  have hMem : b ∈ S.erase a := hb ▸ mem_singleton_self b
  have hn := (mem_erase.mp hMem).1.symm
  exact ⟨b,hn,pair_eq_of_members hS ha (mem_erase.mp hMem).2 hn⟩

omit [DecidableEq V] in
private theorem four_cycle_of_adjacent {G : SimpleGraph V} {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h01 : G.Adj a b) (h12 : G.Adj b c) (h23 : G.Adj c d) (h30 : G.Adj d a) :
    cycleGraph 4 ⊑ G := by
  refine ⟨⟨⟨![a,b,c,d],?_⟩,?_⟩⟩
  · intro i j hi
    fin_cases i <;> fin_cases j <;> first
    | exact h01 | exact h01.symm
    | exact h12 | exact h12.symm
    | exact h23 | exact h23.symm
    | exact h30 | exact h30.symm
    | exact absurd hi (by decide)
  · intro i j he
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (hab he).elim | exact (hab he.symm).elim
    | exact (hac he).elim | exact (hac he.symm).elim
    | exact (had he).elim | exact (had he.symm).elim
    | exact (hbc he).elim | exact (hbc he.symm).elim
    | exact (hbd he).elim | exact (hbd he.symm).elim
    | exact (hcd he).elim | exact (hcd he.symm).elim

private theorem repeated_union_implies_cycle {H : Finset (Finset V)} (hH : H.IsUniform 2)
    (hRepeat : H.HasRepeatedDisjointUnion) : cycleGraph 4 ⊑ graphOfPairs H := by
  obtain ⟨A,hA,B,hB,C,hC,D,hD,hAB,_,hUnion,_,_,hAC,_,hBC,_⟩ := hRepeat
  have hSubset : C ⊆ A ∪ B := by
    rw [hUnion]
    exact subset_union_left
  have hHit {S T : Finset V} (hSub : C ⊆ S ∪ T) (hT : T.card = 2) (hne : C ≠ T) :
      ¬Disjoint C S := by
    intro hDis
    apply hne
    apply eq_of_subset_of_card_le
    · intro v hv
      exact (mem_union.mp (hSub hv)).resolve_left (fun hs => Finset.disjoint_left.mp hDis hv hs)
    · rw [hH C hC,hT]
  obtain ⟨a,haC,haA⟩ := not_disjoint_iff.mp (hHit hSubset (hH B hB) hBC.symm)
  obtain ⟨d,hdC,hdB⟩ := not_disjoint_iff.mp
    (hHit (by simpa only [union_comm] using hSubset) (hH A hA) hAC.symm)
  obtain ⟨b,hab,hPairA⟩ := pair_from_member (hH A hA) haA
  obtain ⟨c,hdc,hPairB⟩ := pair_from_member (hH B hB) hdB
  have hbA : b ∈ A := by rw [hPairA]; simp
  have hcB : c ∈ B := by rw [hPairB]; simp
  have hCross {a b : V} (ha : a ∈ A) (hb : b ∈ B) : a ≠ b := by
    intro he
    exact Finset.disjoint_left.mp hAB ha (he.symm ▸ hb)
  have hac := hCross haA hcB
  have had := hCross haA hdB
  have hbc := hCross hbA hcB
  have hbd := hCross hbA hdB
  have hPairC := pair_eq_of_members (hH C hC) haC hdC had
  have hMemD {u : V} (hu : u ∈ A ∪ B) (hOut : u ∉ C) : u ∈ D := by
    rw [hUnion] at hu
    exact (mem_union.mp hu).resolve_left hOut
  have hbD := hMemD (mem_union_left _ hbA) (by simp [hPairC,hab.symm,hbd])
  have hcD := hMemD (mem_union_right _ hcB) (by simp [hPairC,hac.symm,hdc.symm])
  have hPairD := pair_eq_of_members (hH D hD) hbD hcD hbc
  refine four_cycle_of_adjacent hab hac had hbc hbd hdc.symm ?_ ?_ ?_ ?_
  · exact ⟨hab,hPairA ▸ hA⟩
  · exact ⟨hbc, hPairD ▸ hD⟩
  · exact (show (graphOfPairs H).Adj d c from ⟨hdc,hPairB ▸ hB⟩).symm
  · exact (show (graphOfPairs H).Adj a d from ⟨had,hPairC ▸ hC⟩).symm

private theorem cycle_implies_repeated_union {H : Finset (Finset V)}
    (hCycle : cycleGraph 4 ⊑ graphOfPairs H) : H.HasRepeatedDisjointUnion := by
  obtain ⟨f⟩ := hCycle
  let a := f 0
  let b := f 1
  let c := f 2
  let d := f 3
  have hn {i j : Fin 4} (h : i ≠ j) : f i ≠ f j := fun he => h (f.injective' he)
  have hab : a ≠ b := hn (by decide)
  have hac : a ≠ c := hn (by decide)
  have had : a ≠ d := hn (by decide)
  have hbc : b ≠ c := hn (by decide)
  have hbd : b ≠ d := hn (by decide)
  have hcd : c ≠ d := hn (by decide)
  have h01 : (graphOfPairs H).Adj a b := f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1)
  have h12 : (graphOfPairs H).Adj b c := f.toHom.map_adj (by decide : (cycleGraph 4).Adj 1 2)
  have h23 : (graphOfPairs H).Adj c d := f.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 3)
  have h03 : (graphOfPairs H).Adj a d := f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 3)
  refine ⟨{a,b},h01.2,{c,d},h23.2,{a,d},h03.2,{b,c},h12.2,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with h | h <;> contradiction
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with h | h <;> (first | contradiction | exact hbd h.symm | exact hcd h.symm)
  · ext u
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  · intro h
    have : a ∈ ({c,d} : Finset V) := h ▸ mem_insert_self _ _
    simp [hac,had] at this
  · intro h
    have : a ∈ ({b,c} : Finset V) := h ▸ mem_insert_self _ _
    simp [hab,hac] at this
  · intro h
    have : b ∈ ({a,d} : Finset V) := h ▸ mem_insert_of_mem (mem_singleton_self _)
    simp [hab.symm,hbd] at this
  · intro h
    have : a ∈ ({b,c} : Finset V) := h ▸ mem_insert_self _ _
    simp [hab,hac] at this
  · intro h
    have : c ∈ ({a,d} : Finset V) := h ▸ mem_insert_self _ _
    simp [hac.symm,hcd] at this
  · intro h
    have : d ∈ ({b,c} : Finset V) := h ▸ mem_insert_of_mem (mem_singleton_self _)
    simp [hbd.symm,hcd.symm] at this

private theorem uniform_two_cycle_iff {H : Finset (Finset V)} (hH : H.IsUniform 2) :
    (cycleGraph 4 ⊑ graphOfPairs H) ↔ H.HasRepeatedDisjointUnion :=
  ⟨cycle_implies_repeated_union,repeated_union_implies_cycle hH⟩

#print axioms uniform_two_cycle_iff

private theorem sym2_toFinset_injective :
    Function.Injective (Sym2.toFinset : Sym2 V → Finset V) := by
  intro a b h
  apply Sym2.ext
  intro x
  simp only [← Sym2.mem_toFinset,h]

private def edgePairs [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (Finset V) :=
  G.edgeFinset.image Sym2.toFinset

private theorem card_edgePairs [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (edgePairs G).card = G.edgeFinset.card :=
  card_image_of_injective _ sym2_toFinset_injective

private theorem pair_mem_edgePairs [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} : {a,b} ∈ edgePairs G ↔ G.Adj a b := by
  rw [← Sym2.toFinset_mk_eq,edgePairs,mem_image]
  constructor
  · rintro ⟨z,hz,hEq⟩
    have hZ := sym2_toFinset_injective hEq
    rw [hZ] at hz
    exact mem_edgeFinset.mp hz
  · intro h
    exact ⟨s(a,b),mem_edgeFinset.mpr h,rfl⟩

private theorem edgePairs_uniform [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (edgePairs G).IsUniform 2 := by
  intro e he
  obtain ⟨z,hz,rfl⟩ := mem_image.mp he
  exact G.card_toFinset_mem_edgeFinset ⟨z,hz⟩

private theorem graphOfPairs_edgePairs [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphOfPairs (edgePairs G) = G := by
  ext a b
  change (a ≠ b ∧ {a,b} ∈ edgePairs G) ↔ G.Adj a b
  exact ⟨fun h => (pair_mem_edgePairs G).mp h.2,
    fun h => ⟨h.ne,(pair_mem_edgePairs G).mpr h⟩⟩

private theorem edgePairs_graphOfPairs [Fintype V] {H : Finset (Finset V)}
    [DecidableRel (graphOfPairs H).Adj] (hH : H.IsUniform 2) :
    edgePairs (graphOfPairs H) = H := by
  ext e
  constructor
  · intro he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    induction z using Sym2.ind with
    | h a b =>
      have hAdj : (graphOfPairs H).Adj a b := mem_edgeFinset.mp hz
      rw [Sym2.toFinset_mk_eq]
      exact hAdj.2
  · intro he
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp (hH e he)
    exact (pair_mem_edgePairs (graphOfPairs H)).mpr ⟨hab,he⟩

/-- The rank-two forcing threshold is the extremal number for the four-cycle, plus one. -/
theorem forcingThreshold_two (n : ℕ) :
    Erdos643.forcingThreshold n 2 = SimpleGraph.extremalNumber n (cycleGraph 4) + 1 := by
  classical
  apply le_antisymm
  · apply (Erdos643.forcingThreshold_le_iff n 2 _).mpr
    intro H hH hCard
    by_contra hAvoid
    have hFree : (cycleGraph 4).Free (graphOfPairs H) :=
      fun h => hAvoid ((uniform_two_cycle_iff hH).mp h)
    have hG := card_edgeFinset_le_extremalNumber hFree
    have hCount := card_edgePairs (graphOfPairs H)
    rw [edgePairs_graphOfPairs hH] at hCount
    rw [← hCount,Fintype.card_fin] at hG
    exact (Nat.not_succ_le_self _) (hCard.trans hG)
  · have hBound : SimpleGraph.extremalNumber n (cycleGraph 4) ≤ Erdos643.forcingThreshold n 2 - 1 := by
      simpa only [Fintype.card_fin] using
        (extremalNumber_le_iff (V := Fin n) (cycleGraph 4) (Erdos643.forcingThreshold n 2 - 1)).mpr (by
          intro G _ hFree
          have hUniform := edgePairs_uniform G
          have hAvoid : ¬ (edgePairs G).HasRepeatedDisjointUnion := by
            intro hRep
            have hCycle := (uniform_two_cycle_iff hUniform).mpr hRep
            rw [graphOfPairs_edgePairs] at hCycle
            exact hFree hCycle
          have hLess : (edgePairs G).card < Erdos643.forcingThreshold n 2 := by
            by_contra! hMany
            exact hAvoid ((Erdos643.forcingThreshold_le_iff n 2 _).mp le_rfl _ hUniform hMany)
          rw [card_edgePairs] at hLess
          omega)
    have hPos : 1 ≤ Erdos643.forcingThreshold n 2 := by unfold Erdos643.forcingThreshold; omega
    omega

#print axioms forcingThreshold_two

end Erdos643SmallRanks
