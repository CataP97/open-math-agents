import Erdos643CompactLabels
import Erdos643BinaryColor
import Erdos643Switch
import ShadowGap

/-! Compact prime-field examples with a quadratic excess over the pair shadow. -/

namespace Erdos643CompactShadow

open Finset
open Erdos643ShadowGap (changed shiftedInput injective_shifted_input pairShadow half half_skew half_card)

abbrev ColoredVertex (F : Type*) (colorCount : ℕ) :=
  (Fin 3 × F) ⊕ (Fin 2 × (F × Fin colorCount))

abbrev Coloring (F : Type*) (colorCount : ℕ) := Fin 2 → (F × F) → Fin colorCount

abbrev Vertex (F : Type*) := ColoredVertex F 7
abbrev Colors (F : Type*) := Coloring F 7

variable {colorCount : ℕ}

private def part {F : Type*} : ColoredVertex F colorCount → Fin 3 ⊕ Fin 2 :=
  Sum.elim (Sum.inl ∘ Prod.fst) (Sum.inr ∘ Prod.fst)

private def raw {F : Type*} : ColoredVertex F colorCount → F :=
  Sum.elim Prod.snd (Prod.fst ∘ Prod.snd)

private def terminalEmbedding (F : Type*) : (Fin 3 × F) ↪ ColoredVertex F colorCount :=
  ⟨Sum.inl, Sum.inl_injective⟩

variable {F : Type*}

private def terminals (a : Fin 3 → F) : Finset (ColoredVertex F colorCount) :=
  (Erdos643ShadowGap.transversal a).map (terminalEmbedding (colorCount := colorCount) F)

@[simp] private theorem mem_terminals {a : Fin 3 → F} {i : Fin 3} {v : F} :
    Sum.inl (i,v) ∈ terminals (colorCount := colorCount) a ↔ v = a i := by
  simp [terminals,terminalEmbedding]

@[simp] private theorem aux_not_mem_terminals (a : Fin 3 → F) (v : Fin 2 × (F × Fin colorCount)) :
    Sum.inr v ∉ terminals a := by
  intro h
  obtain ⟨z,_,hz⟩ := mem_map.mp h
  change Sum.inl z = Sum.inr v at hz
  cases hz

@[simp] private theorem card_terminals (a : Fin 3 → F) : (terminals (colorCount := colorCount) a).card = 3 := by
  simp [terminals,Erdos643ShadowGap.transversal]

variable [Field F] [DecidableEq F]

private def blockVertex (c : Coloring F colorCount) (u : F × F) : Fin 3 ⊕ Fin 2 → ColoredVertex F colorCount
  | .inl i => .inl (i,terminalValue u i)
  | .inr j => .inr (j,linearValue (auxiliaryRow j) u,c j u)

omit [DecidableEq F] in
@[simp] private theorem part_blockVertex (c : Coloring F colorCount) (u : F × F) (i : Fin 3 ⊕ Fin 2) :
    part (blockVertex c u i) = i := by cases i <;> rfl

private def block (c : Coloring F colorCount) (u : F × F) : Finset (ColoredVertex F colorCount) :=
  univ.map ⟨blockVertex c u, fun i j h => by simpa using congrArg part h⟩

omit [DecidableEq F] in
private theorem mem_block_iff {c : Coloring F colorCount} {u : F × F} {x : ColoredVertex F colorCount} :
    x ∈ block c u ↔ blockVertex c u (part x) = x := by
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := mem_map.mp h
    change blockVertex c u i = x at hi
    rw [← hi, part_blockVertex]
  · exact fun h => mem_map.mpr ⟨part x,mem_univ _,h⟩

omit [DecidableEq F] in
@[simp] private theorem mem_block_terminal {c : Coloring F colorCount} {u : F × F} {i : Fin 3} {v : F} :
    Sum.inl (i,v) ∈ block c u ↔ v = terminalValue u i := by
  rw [mem_block_iff]
  simp [blockVertex,part,eq_comm]

omit [DecidableEq F] in
@[simp] private theorem mem_block_aux {c : Coloring F colorCount} {u : F × F} {j : Fin 2} {v : F} {k : Fin colorCount} :
    Sum.inr (j,v,k) ∈ block c u ↔
      v = linearValue (auxiliaryRow j) u ∧ k = c j u := by
  rw [mem_block_iff]
  simp [blockVertex,part,eq_comm]

omit [DecidableEq F] in
@[simp] private theorem block_card (c : Coloring F colorCount) (u : F × F) : (block c u).card = 5 := by
  simp [block]

omit [DecidableEq F] in
private theorem part_inj_block {c : Coloring F colorCount} {u : F × F} {x y : ColoredVertex F colorCount}
    (hx : x ∈ block c u) (hy : y ∈ block c u) (h : part x = part y) : x = y := by
  exact (mem_block_iff.mp hx).symm.trans
    ((congrArg (blockVertex c u) h).trans (mem_block_iff.mp hy))

omit [DecidableEq F] in
private theorem raw_of_mem_block {c : Coloring F colorCount} {u : F × F} {x : ColoredVertex F colorCount} (hx : x ∈ block c u) :
    raw x = linearValue (vertexRow (part x)) u := by
  rw [← mem_block_iff.mp hx,part_blockVertex]
  cases part x <;> rfl

private def IndependentRows (F : Type*) [Field F] : Prop :=
  ∀ i j : Fin 3 ⊕ Fin 2, i ≠ j → linearDet (vertexRow (F := F) i) (vertexRow j) ≠ 0

omit [DecidableEq F] in
private theorem unique_pair_block (hInd : IndependentRows F) {c : Coloring F colorCount} {u v : F × F}
    {x y : ColoredVertex F colorCount} (hxy : x ≠ y) (hxU : x ∈ block c u) (hyU : y ∈ block c u)
    (hxV : x ∈ block c v) (hyV : y ∈ block c v) : u = v := by
  have hPart : part x ≠ part y := fun h => hxy (part_inj_block hxU hyU h)
  apply (linearPair (vertexRow (part x)) (vertexRow (part y)) (hInd _ _ hPart)).injective
  exact Prod.ext ((raw_of_mem_block hxU).symm.trans (raw_of_mem_block hxV))
    ((raw_of_mem_block hyU).symm.trans (raw_of_mem_block hyV))

private theorem same_block_of_common_pair (hInd : IndependentRows F) {c : Coloring F colorCount}
    {u v : F × F} {P : Finset (ColoredVertex F colorCount)} (hP : P.card = 2)
    (hU : P ⊆ block c u) (hV : P ⊆ block c v) : u = v := by
  by_contra h
  have hcard : P.card ≤ 1 := card_le_one.mpr fun x hx y hy => by
    by_contra hn
    exact h (unique_pair_block hInd hn (hU hx) (hU hy) (hV hx) (hV hy))
  omega

private def ExtraTable (S : Set F) (t : Fin 3 → F) : Prop :=
  t 2 = 2 * t 0 + 3 * t 1 ∧ t 2 - t 0 - t 1 ∈ S

private def IsExtra (S : Set F) (E : Finset (ColoredVertex F colorCount)) : Prop :=
  ∃ t : Fin 3 → F, E = terminals t ∧ ExtraTable S t

private def IsBlock (c : Coloring F colorCount) (E : Finset (ColoredVertex F colorCount)) : Prop :=
  ∃ u : F × F, E ⊆ block c u

private def Edge (c : Coloring F colorCount) (S : Set F) (E : Finset (ColoredVertex F colorCount)) : Prop :=
  IsBlock c E ∨ IsExtra S E

omit [DecidableEq F] in
private theorem block_if_aux {c : Coloring F colorCount} {S : Set F} {E : Finset (ColoredVertex F colorCount)}
    (hE : Edge c S E) {v : Fin 2 × (F × Fin colorCount)} (hv : Sum.inr v ∈ E) : IsBlock c E := by
  rcases hE with h | ⟨t,rfl,_⟩
  · exact h
  · exact (aux_not_mem_terminals t v hv).elim

omit [DecidableEq F] in
private theorem part_inj_edge {c : Coloring F colorCount} {S : Set F} {E : Finset (ColoredVertex F colorCount)}
    (hE : Edge c S E) {x y : ColoredVertex F colorCount} (hx : x ∈ E) (hy : y ∈ E)
    (h : part x = part y) : x = y := by
  rcases hE with ⟨u,hU⟩ | ⟨t,rfl,_⟩
  · exact part_inj_block (hU hx) (hU hy) h
  · rcases x with ⟨i,v⟩ | v
    · rcases y with ⟨j,w⟩ | w
      · obtain rfl : i = j := Sum.inl.inj h
        rw [mem_terminals.mp hx,mem_terminals.mp hy]
      · exact (aux_not_mem_terminals t w hy).elim
    · exact (aux_not_mem_terminals t v hx).elim

omit [DecidableEq F] in
private theorem oldTable_no_extra {S : Set F} (h0 : (0 : F) ∉ S) (u : F × F) :
    ¬ ExtraTable S (terminalValue u) := by
  intro h
  have eq : terminalValue u 2 - terminalValue u 0 - terminalValue u 1 = 0 := by
    simp [terminalValue,oldRow,linearValue]
  exact h0 (eq ▸ h.2)

omit [DecidableEq F] in
private theorem is_terminal_edge {c : Coloring F colorCount} {S : Set F} {E : Finset (ColoredVertex F colorCount)}
    (hE : Edge c S E) (hCard : E.card = 3)
    (hNoAux : ∀ v : Fin 2 × (F × Fin colorCount), Sum.inr v ∉ E) :
    ∃ t, E = terminals t ∧ Erdos643ShadowGap.baseEdge S (t 0) (t 1) (t 2) := by
  rcases hE with ⟨u,hu⟩ | ⟨t,rfl,ht⟩
  · refine ⟨terminalValue u,eq_of_subset_of_card_le ?_ (by simp [hCard]),Or.inl ?_⟩
    · rintro (⟨i,v⟩ | v) hv
      · exact mem_terminals.mpr (mem_block_terminal.mp (hu hv))
      · exact (hNoAux v hv).elim
    · simp [terminalValue,oldRow,linearValue]
  · exact ⟨t,rfl,Or.inr ht⟩

omit [Field F] in
private theorem aligned_terminals {a : Fin 3 → F} {P : Finset (ColoredVertex F colorCount)}
    {i : Fin 3} {z : F} (h : insert (Sum.inl (i,z)) P = terminals a)
    {j : Fin 3} (hj : j ≠ i) : Sum.inl (j,a j) ∈ P := by
  have hIn : Sum.inl (j,a j) ∈ insert (Sum.inl (i,z)) P := by rw [h]; simp
  exact (mem_insert.mp hIn).resolve_left (by simp [hj])

omit [DecidableEq F] in
private theorem replacement_of_extra {S : Set F} {a : Fin 3 → F} (ha : ExtraTable S a)
    {u : F × F} {i : Fin 3} (hPairs : ∀ j, j ≠ i → a j = terminalValue u j) :
    changeScale i * a i = linearValue (newRow i) u := by
  fin_cases i
  · have h1 := hPairs 1 (by decide)
    have h2 := hPairs 2 (by decide)
    simp [changeScale,newRow,linearValue,terminalValue,oldRow] at h1 h2 ⊢
    linear_combination -ha.1 + h2 - 3*h1
  · have h0 := hPairs 0 (by decide)
    have h2 := hPairs 2 (by decide)
    simp [changeScale,newRow,linearValue,terminalValue,oldRow] at h0 h2 ⊢
    linear_combination -ha.1 + h2 - 2*h0
  · have h0 := hPairs 0 (by decide)
    have h1 := hPairs 1 (by decide)
    simp [changeScale,newRow,linearValue,terminalValue,oldRow] at h0 h1 ⊢
    linear_combination ha.1 + 2*h0 + 3*h1

private theorem extra_pair_agrees {c : Coloring F colorCount} {S : Set F} {a : Fin 3 → F}
    {P : Finset (ColoredVertex F colorCount)} {u : F × F} {i : Fin 3} {z : F}
    (hExtra : insert (Sum.inl (i,z)) P = terminals a) (hA : ExtraTable S a)
    (hBlock : P ⊆ block c u) :
    (∀ j, j ≠ i → a j = terminalValue u j) ∧
      linearValue (newRow i) u = changeScale i * z := by
  have hArg : z = a i := mem_terminals.mp (hExtra ▸ mem_insert_self _ _)
  have hPairs (j) (hj : j ≠ i) : a j = terminalValue u j :=
    mem_block_terminal.mp (hBlock (aligned_terminals hExtra hj))
  exact ⟨hPairs,(replacement_of_extra hA hPairs).symm.trans (congrArg _ hArg.symm)⟩

private structure GoodRows (F : Type*) [Field F] : Prop where
  pair : IndependentRows F
  old : ∀ j i, linearDet (auxiliaryRow (F := F) j) (scaledOldRow i) ≠ 0
  new : ∀ j i, linearDet (auxiliaryRow (F := F) j) (newRow i) ≠ 0
  two : (2 : F) ≠ 0
  three : (3 : F) ≠ 0

private def GoodColors (g : GoodRows F) (c : Coloring F colorCount) : Prop :=
  ∀ j i u, transition j i (g.old j i) (g.new j i) u ≠ u →
    c j (transition j i (g.old j i) (g.new j i) u) ≠ c j u

omit [DecidableEq F] in
private theorem exists_good_colors [Fintype F] (g : GoodRows F) :
    ∃ c : Colors F, GoodColors g c := by
  classical
  have h (j : Fin 2) : ∃ c : (F × F) → Fin 7,
      ∀ i u, transition j i (g.old j i) (g.new j i) u ≠ u →
        c (transition j i (g.old j i) (g.new j i) u) ≠ c u := by
    obtain ⟨d,hd⟩ := exists_permutation_coloring
      (fun i : Fin 3 => transition j i (g.old j i) (g.new j i))
    have hc : 2 * Fintype.card (Fin 3) + 1 = 7 := by simp
    refine ⟨fun u => Fin.cast hc (d u),?_⟩
    intro i u hNu he
    exact hd i u hNu (Fin.ext (congrArg Fin.val he))
  choose cs hcs using h
  exact ⟨cs, hcs⟩

private theorem all_block_no_switch {c : Coloring F colorCount} {S : Set F} (g : GoodRows F)
    (s : Switch (Edge c S))
    (a : IsBlock c (insert s.x s.P)) (b : IsBlock c (insert s.y s.P))
    (d : IsBlock c (insert s.x s.Q)) (e : IsBlock c (insert s.y s.Q)) : False := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  obtain ⟨w,hw⟩ := d
  obtain ⟨t,ht⟩ := e
  have huv := same_block_of_common_pair g.pair s.cardP
    ((subset_insert _ _).trans hu) ((subset_insert _ _).trans hv)
  have hwt := same_block_of_common_pair g.pair s.cardQ
    ((subset_insert _ _).trans hw) ((subset_insert _ _).trans ht)
  subst v
  subst t
  have huw := unique_pair_block g.pair s.ne (hu (mem_insert_self _ _)) (hv (mem_insert_self _ _))
    (hw (mem_insert_self _ _)) (ht (mem_insert_self _ _))
  subst w
  have hCard := card_le_card (union_subset hu ht)
  rw [card_union_of_disjoint s.disjoint_diag, card_insert_of_notMem s.xP,
    card_insert_of_notMem s.yQ,s.cardP,s.cardQ,block_card] at hCard
  omega

private theorem terminal_no_switch {c : Coloring F colorCount} {S : Set F} (g : GoodRows F)
    (hS : ∀ z ∈ S, -z ∉ S) (s : Switch (Edge c S))
    (hx : ∀ v : Fin 2 × (F × Fin colorCount), s.x ≠ Sum.inr v)
    (hy : ∀ v : Fin 2 × (F × Fin colorCount), s.y ≠ Sum.inr v)
    (hp : ∀ v : Fin 2 × (F × Fin colorCount), Sum.inr v ∉ s.P)
    (hq : ∀ v : Fin 2 × (F × Fin colorCount), Sum.inr v ∉ s.Q) : False := by
  obtain ⟨a,ha,haE⟩ := is_terminal_edge s.first (by rw [card_insert_of_notMem s.xP,s.cardP])
    (fun v => by simp [Ne.symm (hx v),hp v])
  obtain ⟨b,hb,hbE⟩ := is_terminal_edge s.fourth (by rw [card_insert_of_notMem s.yQ,s.cardQ])
    (fun v => by simp [Ne.symm (hy v),hq v])
  obtain ⟨d,hd,hdE⟩ := is_terminal_edge s.second (by rw [card_insert_of_notMem s.yP,s.cardP])
    (fun v => by simp [Ne.symm (hy v),hp v])
  obtain ⟨e,he,heE⟩ := is_terminal_edge s.third (by rw [card_insert_of_notMem s.xQ,s.cardQ])
    (fun v => by simp [Ne.symm (hx v),hq v])
  apply Erdos643ShadowGap.base_no_repeated_union hS g.two g.three haE hbE hdE heE
  · apply (disjoint_map (terminalEmbedding (colorCount := colorCount) F)).mp
    change Disjoint (terminals a) (terminals b)
    rw [← ha,← hb]
    exact s.disjoint_diag
  · apply (disjoint_map (terminalEmbedding (colorCount := colorCount) F)).mp
    change Disjoint (terminals d) (terminals e)
    rw [← hd,← he]
    exact s.swapApices.disjoint_diag
  · apply map_injective (terminalEmbedding (colorCount := colorCount) F)
    rw [map_union,map_union]
    change terminals a ∪ terminals b = terminals d ∪ terminals e
    rw [← ha,← hb,← hd,← he]
    exact s.diag_union
  · intro h
    have hEq : insert s.x s.P = insert s.y s.P := ha.trans ((congrArg (Finset.map (terminalEmbedding (colorCount := colorCount) F)) h).trans hd.symm)
    have hin : s.x ∈ insert s.y s.P := hEq ▸ mem_insert_self _ _
    exact (mem_insert.mp hin).elim s.ne s.xP
  · intro h
    have hEq : insert s.y s.Q = insert s.y s.P := hb.trans ((congrArg (Finset.map (terminalEmbedding (colorCount := colorCount) F)) h).trans hd.symm)
    obtain ⟨z,hz⟩ := card_pos.mp (by rw [s.cardQ]; decide : 0 < s.Q.card)
    have hz' : z ∈ insert s.y s.P := hEq ▸ mem_insert_of_mem hz
    rcases mem_insert.mp hz' with h | h
    · exact s.yQ (h ▸ hz)
    · exact disjoint_left.mp s.disjoint h hz

private theorem terminal_apices_forbid_extra {c : Coloring F colorCount} {S : Set F} {P : Finset (ColoredVertex F colorCount)}
    {i j : Fin 3} {a b : F} (hij : i ≠ j) (hy : Sum.inl (j,b) ∉ P)
    (hxE : IsExtra S (insert (Sum.inl (i,a)) P))
    (hyE : Edge c S (insert (Sum.inl (j,b)) P)) : False := by
  obtain ⟨t,heq,_⟩ := hxE
  have hMem := aligned_terminals heq hij.symm
  have he := part_inj_edge hyE (mem_insert_self _ _) (mem_insert_of_mem hMem) rfl
  exact hy (he ▸ hMem)

private theorem shared_aux_pair_no_switch {c : Coloring F colorCount} {S : Set F} (g : GoodRows F)
    (s : Switch (Edge c S)) {i j : Fin 3} {a b : F}
    (hx : s.x = Sum.inl (i,a)) (hy : s.y = Sum.inl (j,b))
    (hP : ∃ v : Fin 2 × (F × Fin colorCount), Sum.inr v ∈ s.P) : False := by
  obtain ⟨v,hv⟩ := hP
  have hA := block_if_aux s.first (mem_insert_of_mem hv)
  have hB := block_if_aux s.second (mem_insert_of_mem hv)
  obtain ⟨u,hu⟩ := hA
  obtain ⟨w,hw⟩ := hB
  have huw := same_block_of_common_pair g.pair s.cardP
    ((subset_insert _ _).trans hu) ((subset_insert _ _).trans hw)
  subst w
  have hij : i ≠ j := by
    intro he
    apply s.ne
    apply part_inj_block (hu (mem_insert_self _ _)) (hw (mem_insert_self _ _))
    rw [hx,hy]
    exact congrArg Sum.inl he
  have hno1 : ¬ IsExtra S (insert s.x s.Q) := by
    intro h
    exact terminal_apices_forbid_extra hij (hy ▸ s.yQ) (hx ▸ h) (hy ▸ s.fourth)
  have hno2 : ¬ IsExtra S (insert s.y s.Q) := by
    intro h
    exact terminal_apices_forbid_extra hij.symm (hx ▸ s.xQ) (hy ▸ h) (hx ▸ s.third)
  exact all_block_no_switch g s ⟨u,hu⟩ ⟨u,hw⟩
    (s.third.resolve_right hno1) (s.fourth.resolve_right hno2)

private theorem auxiliary_terminal_one_extra {c : Coloring F colorCount} {S : Set F}
    (g : GoodRows F) (hC : GoodColors g c) (h0 : (0 : F) ∉ S)
    (s : Switch (Edge c S)) {j : Fin 2} {v : F} {k : Fin colorCount} {i : Fin 3} {z : F}
    (hx : s.x = Sum.inr (j,v,k)) (hy : s.y = Sum.inl (i,z))
    (hExtra : IsExtra S (insert s.y s.P)) (hBlock : IsBlock c (insert s.y s.Q)) : False := by
  obtain ⟨u,hu⟩ := block_if_aux (v := (j,v,k)) s.first (by rw [← hx]; exact mem_insert_self _ _)
  obtain ⟨w,hw⟩ := block_if_aux (v := (j,v,k)) s.third (by rw [← hx]; exact mem_insert_self _ _)
  obtain ⟨w',hw'⟩ := hBlock
  have hww' := same_block_of_common_pair g.pair s.cardQ
    ((subset_insert _ _).trans hw) ((subset_insert _ _).trans hw')
  subst w'
  obtain ⟨t,hT,hTE⟩ := hExtra
  have hTEq : insert (Sum.inl (i,z)) s.P = terminals t := by rwa [← hy]
  obtain ⟨hMatches,hReplace⟩ := extra_pair_agrees hTEq hTE ((subset_insert _ _).trans hu)
  have hXu := mem_block_aux.mp (hx ▸ hu (mem_insert_self _ _))
  have hXw := mem_block_aux.mp (hx ▸ hw (mem_insert_self _ _))
  have hYw := mem_block_terminal.mp (hy ▸ hw' (mem_insert_self _ _))
  have huew : transition j i (g.old j i) (g.new j i) u = w := by
    apply (transition_iff (g.old j i) (g.new j i) u w).mpr
    exact ⟨hXu.1.symm.trans hXw.1,hReplace.trans (by rw [scaledOldValue,hYw])⟩
  have hNe : u ≠ w := by
    intro he
    have hz : z = t i := mem_terminals.mp (hTEq ▸ mem_insert_self _ _)
    have hId : t = terminalValue u := funext fun q => by
      by_cases hqi : q = i
      · subst q
        exact hz.symm.trans (hYw.trans (congrArg (fun t => terminalValue t i) he.symm))
      · exact hMatches q hqi
    exact oldTable_no_extra h0 u (hId ▸ hTE)
  exact hC j i u (by rwa [huew,ne_comm]) (by rw [huew]; exact hXw.2.symm.trans hXu.2)

private theorem auxiliary_terminal_two_extra {c : Coloring F colorCount} {S : Set F}
    (g : GoodRows F) (s : Switch (Edge c S))
    {j : Fin 2} {v : F} {k : Fin colorCount} {i : Fin 3} {z : F}
    (hx : s.x = Sum.inr (j,v,k)) (hy : s.y = Sum.inl (i,z))
    (hEP : IsExtra S (insert s.y s.P)) (hEQ : IsExtra S (insert s.y s.Q)) : False := by
  obtain ⟨u,hu⟩ := block_if_aux (v := (j,v,k)) s.first (by rw [← hx]; exact mem_insert_self _ _)
  obtain ⟨w,hw⟩ := block_if_aux (v := (j,v,k)) s.third (by rw [← hx]; exact mem_insert_self _ _)
  obtain ⟨a,haEq,ha⟩ := hEP
  obtain ⟨b,hbEq,hb⟩ := hEQ
  have hA : insert (Sum.inl (i,z)) s.P = terminals a := by rwa [← hy]
  have hB : insert (Sum.inl (i,z)) s.Q = terminals b := by rwa [← hy]
  obtain ⟨hAm,hAv⟩ := extra_pair_agrees hA ha ((subset_insert _ _).trans hu)
  obtain ⟨hBm,hBv⟩ := extra_pair_agrees hB hb ((subset_insert _ _).trans hw)
  have hXu := mem_block_aux.mp (hx ▸ hu (mem_insert_self _ _))
  have hXw := mem_block_aux.mp (hx ▸ hw (mem_insert_self _ _))
  have he : u = w := (linearPair (auxiliaryRow j) (newRow i) (g.new j i)).injective
    (Prod.ext (hXu.1.symm.trans hXw.1) (hAv.trans hBv.symm))
  subst w
  have hj : ∃ l : Fin 3, l ≠ i := by fin_cases i <;> first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩
  obtain ⟨l,hl⟩ := hj
  have hPa := aligned_terminals hA hl
  have hQb := aligned_terminals hB hl
  rw [hAm l hl] at hPa
  rw [hBm l hl] at hQb
  exact disjoint_left.mp s.disjoint hPa hQb

private theorem auxiliary_terminal_no_switch {c : Coloring F colorCount} {S : Set F}
    (g : GoodRows F) (hC : GoodColors g c) (h0 : (0 : F) ∉ S)
    (s : Switch (Edge c S)) {j : Fin 2} {v : F} {k : Fin colorCount} {i : Fin 3} {z : F}
    (hx : s.x = Sum.inr (j,v,k)) (hy : s.y = Sum.inl (i,z)) : False := by
  rcases s.second with hB | hE <;> rcases s.fourth with hB' | hE'
  · exact all_block_no_switch g s
      (block_if_aux (v := (j,v,k)) s.first (by rw [← hx]; exact mem_insert_self _ _)) hB
      (block_if_aux (v := (j,v,k)) s.third (by rw [← hx]; exact mem_insert_self _ _)) hB'
  · exact auxiliary_terminal_one_extra g hC h0 s.swapPairs hx hy hE' hB
  · exact auxiliary_terminal_one_extra g hC h0 s hx hy hE hB'
  · exact auxiliary_terminal_two_extra g s hx hy hE hE'

private theorem no_switch {c : Coloring F colorCount} {S : Set F} (g : GoodRows F)
    (hC : GoodColors g c) (hS : ∀ z ∈ S, -z ∉ S) (h0 : (0 : F) ∉ S)
    (s : Switch (Edge c S)) : False := by
  cases hx : s.x with
  | inl x =>
    obtain ⟨i,a⟩ := x
    cases hy : s.y with
    | inl y =>
      obtain ⟨j,b⟩ := y
      by_cases hP : ∃ v : Fin 2 × (F × Fin colorCount), Sum.inr v ∈ s.P
      · exact shared_aux_pair_no_switch g s hx hy hP
      by_cases hQ : ∃ v : Fin 2 × (F × Fin colorCount), Sum.inr v ∈ s.Q
      · exact shared_aux_pair_no_switch g s.swapPairs hx hy hQ
      exact terminal_no_switch g hS s (by simp [hx]) (by simp [hy])
        (not_exists.mp hP) (not_exists.mp hQ)
    | inr y =>
      obtain ⟨j,v,k⟩ := y
      exact auxiliary_terminal_no_switch g hC h0 s.swapApices hy hx
  | inr x =>
    obtain ⟨j,v,k⟩ := x
    cases hy : s.y with
    | inl y =>
      obtain ⟨i,z⟩ := y
      exact auxiliary_terminal_no_switch g hC h0 s hx hy
    | inr y =>
      exact all_block_no_switch g s
        (block_if_aux (v := (j,v,k)) s.first (by rw [← hx]; exact mem_insert_self _ _))
        (block_if_aux (v := y) s.second (by rw [← hy]; exact mem_insert_self _ _))
        (block_if_aux (v := (j,v,k)) s.third (by rw [← hx]; exact mem_insert_self _ _))
        (block_if_aux (v := y) s.fourth (by rw [← hy]; exact mem_insert_self _ _))

section Counting

variable [Fintype F]

private def blockSubsets (c : Coloring F colorCount) (k : ℕ) : Finset (Finset (ColoredVertex F colorCount)) :=
  univ.biUnion fun u : F × F => (block c u).powersetCard k

private theorem blockSubsets_card (g : GoodRows F) (c : Coloring F colorCount) {k : ℕ} (hk : 2 ≤ k) :
    (blockSubsets c k).card = Fintype.card F ^ 2 * (5 : ℕ).choose k := by
  unfold blockSubsets
  have hPairwise : ((univ : Finset (F × F)) : Set (F × F)).PairwiseDisjoint
      (fun u => (block c u).powersetCard k) := by
    intro u _ v _ huv
    apply disjoint_left.mpr
    intro E hu hv
    obtain ⟨hEU,hEc⟩ := mem_powersetCard.mp hu
    have hEV := (mem_powersetCard.mp hv).1
    have hSize : E.card ≤ 1 := card_le_one.mpr fun x hx y hy => by
      by_contra hxy
      exact huv (unique_pair_block g.pair hxy (hEU hx) (hEU hy) (hEV hx) (hEV hy))
    omega
  rw [card_biUnion hPairwise]
  simp [card_powersetCard,Fintype.card_prod,pow_two]

private def extraEdges (S : Finset F) : Finset (Finset (ColoredVertex F colorCount)) :=
  (S ×ˢ (univ : Finset F)).image fun q => terminals (changed (shiftedInput q))

omit [DecidableEq F] [Fintype F] in
private theorem injective_changed_terminals :
    Function.Injective (fun u : F × F => terminals (colorCount := colorCount) (changed u)) := by
  intro u v he
  change terminals (changed u) = terminals (changed v) at he
  have h0 : Sum.inl (0,u.1) ∈ terminals (colorCount := colorCount) (changed u) := by simp [changed]
  have h1 : Sum.inl (1,u.2) ∈ terminals (colorCount := colorCount) (changed u) := by simp [changed]
  rw [he] at h0 h1
  exact Prod.ext (by simpa [changed] using mem_terminals.mp h0)
    (by simpa [changed] using mem_terminals.mp h1)

private theorem extraEdges_card (S : Finset F) :
    (extraEdges (colorCount := colorCount) S).card = S.card * Fintype.card F := by
  have hi : Function.Injective (fun q : F × F => terminals (colorCount := colorCount) (changed (shiftedInput q))) :=
    injective_changed_terminals.comp injective_shifted_input
  unfold extraEdges
  rw [card_image_of_injective _ hi,card_product,card_univ]

private theorem mem_extraEdges {S : Finset F} {E : Finset (ColoredVertex F colorCount)}
    (h : E ∈ extraEdges S) : IsExtra (S : Set F) E := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp h
  refine ⟨changed (shiftedInput q),rfl,rfl,?_⟩
  change 2 * (q.1 - 2 * q.2) + 3 * q.2 - (q.1 - 2 * q.2) - q.2 ∈ S
  have hEq : 2 * (q.1 - 2 * q.2) + 3 * q.2 - (q.1 - 2 * q.2) - q.2 = q.1 := by ring
  rw [hEq]
  exact (mem_product.mp hq).1

private theorem block_and_extra_disjoint (c : Coloring F colorCount) {S : Finset F} (h0 : (0 : F) ∉ S) :
    Disjoint (blockSubsets c 3) (extraEdges S) := by
  apply disjoint_left.mpr
  intro E hBlock hExtra
  obtain ⟨u,_,hu⟩ := mem_biUnion.mp hBlock
  obtain ⟨t,rfl,ht⟩ := mem_extraEdges hExtra
  have hId : t = terminalValue u := funext fun j =>
    mem_block_terminal.mp ((mem_powersetCard.mp hu).1
      (show Sum.inl (j,t j) ∈ terminals t from mem_terminals.mpr rfl))
  exact oldTable_no_extra h0 u (hId ▸ ht)

private def family (c : Coloring F colorCount) (S : Finset F) : Finset (Finset (ColoredVertex F colorCount)) :=
  blockSubsets c 3 ∪ extraEdges S

private theorem family_card (g : GoodRows F) (c : Coloring F colorCount) {S : Finset F} (h0 : (0 : F) ∉ S) :
    (family c S).card = 10 * Fintype.card F ^ 2 + S.card * Fintype.card F := by
  rw [family,card_union_of_disjoint (block_and_extra_disjoint c h0),
    blockSubsets_card g c (by decide),extraEdges_card]
  rw [show (5 : ℕ).choose 3 = 10 by decide,Nat.mul_comm 10]

private theorem family_edge {c : Coloring F colorCount} {S : Finset F} {E : Finset (ColoredVertex F colorCount)}
    (he : E ∈ family c S) : E.card = 3 ∧ Edge c (S : Set F) E := by
  rcases mem_union.mp he with h | h
  · obtain ⟨u,_,hu⟩ := mem_biUnion.mp h
    obtain ⟨hU,hcard⟩ := mem_powersetCard.mp hu
    exact ⟨hcard,Or.inl ⟨u,hU⟩⟩
  · obtain ⟨t,rfl,ht⟩ := mem_extraEdges h
    exact ⟨card_terminals t,Or.inr ⟨t,rfl,ht⟩⟩

private theorem family_no_repeat {c : Coloring F colorCount} {S : Finset F} (g : GoodRows F)
    (hC : GoodColors g c) (hSkew : ∀ z ∈ S, -z ∉ S) (h0 : (0 : F) ∉ S) :
    ¬ (family c S).HasRepeatedDisjointUnion :=
  no_repeated_union_of_no_switch (fun _ he => (family_edge he).1) fun s =>
    no_switch g hC hSkew h0 (s.mapPredicate (fun _ he => (family_edge he).2))

omit [DecidableEq F] [Fintype F] in
private theorem terminal_values_cover_pair (g : GoodRows F) {i j : Fin 3}
    (hij : i ≠ j) (x y : F) : ∃ u : F × F, terminalValue u i = x ∧ terminalValue u j = y := by
  let e := linearPair (oldRow i) (oldRow j) (g.pair (.inl i) (.inl j) (by simp [hij]))
  exact ⟨e.symm (x,y),Prod.mk.inj (e.apply_symm_apply (x,y))⟩

omit [Fintype F] in
private theorem terminal_pair_in_block (g : GoodRows F) (c : Coloring F colorCount)
    {a : Fin 3 → F} {P : Finset (ColoredVertex F colorCount)}
    (hp : P ⊆ terminals a) (hpc : P.card = 2) : ∃ u : F × F, P ⊆ block c u := by
  obtain ⟨v,w,hvw,rfl⟩ := card_eq_two.mp hpc
  have hv := hp (mem_insert_self _ _)
  have hw := hp (mem_insert_of_mem (mem_singleton_self _))
  rcases v with ⟨i,x⟩ | v
  · rcases w with ⟨j,y⟩ | w
    · have hix := mem_terminals.mp hv
      have hjy := mem_terminals.mp hw
      have hij : i ≠ j := by
        intro he
        subst j
        exact hvw (congrArg Sum.inl (Prod.ext rfl (hix.trans hjy.symm)))
      obtain ⟨u,hu,hu'⟩ := terminal_values_cover_pair g hij x y
      refine ⟨u,insert_subset (mem_block_terminal.mpr hu.symm) ?_⟩
      exact singleton_subset_iff.mpr (mem_block_terminal.mpr hu'.symm)
    · exact (aux_not_mem_terminals a w hw).elim
  · exact (aux_not_mem_terminals a v hv).elim

private theorem shadow_eq_blockSubsets (g : GoodRows F) (c : Coloring F colorCount) (S : Finset F) :
    pairShadow (family c S) = blockSubsets c 2 := by
  ext P
  constructor
  · intro h
    obtain ⟨e,he,hpE⟩ := mem_biUnion.mp h
    obtain ⟨hp,hpc⟩ := mem_powersetCard.mp hpE
    have hBlock : ∃ u : F × F, P ⊆ block c u := by
      rcases (family_edge he).2 with ⟨u,hu⟩ | ⟨a,rfl,_⟩
      · exact ⟨u,hp.trans hu⟩
      · exact terminal_pair_in_block g c hp hpc
    obtain ⟨u,hu⟩ := hBlock
    exact mem_biUnion.mpr ⟨u,mem_univ _,mem_powersetCard.mpr ⟨hu,hpc⟩⟩
  · intro h
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp h
    obtain ⟨hp,hpc⟩ := mem_powersetCard.mp hu
    have hlt : P.card < (block c u).card := by rw [hpc,block_card]; decide
    obtain ⟨v,hv⟩ := sdiff_nonempty_of_card_lt_card hlt
    obtain ⟨hvU,hvP⟩ := mem_sdiff.mp hv
    have hE : insert v P ∈ family c S := by
      apply mem_union_left _
      exact mem_biUnion.mpr ⟨u,mem_univ _,mem_powersetCard.mpr
        ⟨insert_subset hvU hp,by rw [card_insert_of_notMem hvP,hpc]⟩⟩
    exact mem_biUnion.mpr ⟨insert v P,hE,mem_powersetCard.mpr ⟨subset_insert _ _,hpc⟩⟩

private theorem family_shadow_card (g : GoodRows F) (c : Coloring F colorCount) (S : Finset F) :
    (pairShadow (family c S)).card = 10 * Fintype.card F ^ 2 := by
  rw [shadow_eq_blockSubsets g,blockSubsets_card g c (by decide)]
  rw [show (5 : ℕ).choose 2 = 10 by decide,Nat.mul_comm 10]

omit [Field F] [DecidableEq F] in
theorem colored_vertex_card : Fintype.card (ColoredVertex F colorCount) =
    (3 + 2 * colorCount) * Fintype.card F := by
  simp only [ColoredVertex,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  ring

omit [Field F] [DecidableEq F] in
theorem vertex_card : Fintype.card (Vertex F) = 17 * Fintype.card F :=
  colored_vertex_card (colorCount := 7)

end Counting

private theorem prime_good_rows (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) : GoodRows (ZMod p) := by
  have nz (n : ℕ) (h0 : 0 < n) (h7 : n < 7) : (n : ZMod p) ≠ 0 := by
    intro h
    exact (show n < p by omega).not_ge (Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff n p).mp h))
  have h2 : (2 : ZMod p) ≠ 0 := nz 2 (by decide) (by decide)
  have h3 : (3 : ZMod p) ≠ 0 := nz 3 (by decide) (by decide)
  have h4 : (4 : ZMod p) ≠ 0 := nz 4 (by decide) (by decide)
  have h5 : (5 : ZMod p) ≠ 0 := nz 5 (by decide) (by decide)
  have h6 : (6 : ZMod p) ≠ 0 := nz 6 (by decide) (by decide)
  have h8 : (8 : ZMod p) ≠ 0 := by
    rw [← (show (2 : ZMod p) * 4 = 8 by norm_num)]
    exact mul_ne_zero h2 h4
  refine ⟨?_,?_,?_,h2,h3⟩
  · rintro (i | i) (j | j) hij
    all_goals fin_cases i <;> fin_cases j <;>
      (try (norm_num at hij)) <;> norm_num [vertexRow,oldRow,auxiliaryRow,linearDet]
    all_goals first | exact h2 | exact h3 | exact h4
  · intro j i
    fin_cases j <;> fin_cases i <;> norm_num [auxiliaryRow,scaledOldRow,linearDet]
    all_goals first | exact h2 | exact h3 | exact h6 | exact h8
  · intro j i
    fin_cases j <;> fin_cases i <;> norm_num [auxiliaryRow,newRow,linearDet]
    all_goals first | exact h3 | exact h4 | exact h5 | exact h6

/-- Transfer a separating auxiliary coloring to the hypergraph construction. -/
private theorem prime_field_shadow_gap_from_coloring (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p)
    (c : Coloring (ZMod p) colorCount) (hC : GoodColors (prime_good_rows p hp) c) :
    ∃ H : Finset (Finset (ColoredVertex (ZMod p) colorCount)),
      (∀ e ∈ H, e.card = 3) ∧ ¬ H.HasRepeatedDisjointUnion ∧
      Fintype.card (ColoredVertex (ZMod p) colorCount) = (3+2*colorCount)*p ∧
      H.card = 10 * p ^ 2 + ((p - 1) / 2) * p ∧ (pairShadow H).card = 10 * p ^ 2 := by
  let g := prime_good_rows p hp
  have h0 : (0 : ZMod p) ∉ half p := fun hz => half_skew p 0 hz (by simpa using hz)
  refine ⟨family c (half p),fun _ he => (family_edge he).1,
    family_no_repeat g hC (half_skew p) h0, ?_, ?_, ?_⟩
  · rw [colored_vertex_card,ZMod.card]
  · rw [family_card g c h0,ZMod.card,half_card (by omega)]
  · rw [family_shadow_card g,ZMod.card]

/-- A quadratic excess over the pair shadow on 17p vertices. -/
theorem prime_field_quadratic_shadow_gap (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) :
    ∃ H : Finset (Finset (Vertex (ZMod p))),
      (∀ e ∈ H, e.card = 3) ∧ ¬ H.HasRepeatedDisjointUnion ∧
      Fintype.card (Vertex (ZMod p)) = 17 * p ∧
      H.card = 10 * p ^ 2 + ((p - 1) / 2) * p ∧ (pairShadow H).card = 10 * p ^ 2 := by
  obtain ⟨c,hC⟩ := exists_good_colors (prime_good_rows p hp)
  exact prime_field_shadow_gap_from_coloring p hp c hC

/-- Two auxiliary colors give the same excess on 7p vertices. -/
theorem prime_field_two_color_shadow_gap (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p)
    (hTwo : quadraticChar (ZMod p) 2 = 1) (hThree : quadraticChar (ZMod p) 3 = -1)
    (hFive : quadraticChar (ZMod p) 5 = 1) :
    ∃ H : Finset (Finset (ColoredVertex (ZMod p) 2)),
      (∀ e ∈ H, e.card = 3) ∧ ¬ H.HasRepeatedDisjointUnion ∧
      Fintype.card (ColoredVertex (ZMod p) 2) = 7*p ∧
      H.card = 10*p^2 + ((p-1)/2)*p ∧ (pairShadow H).card = 10*p^2 := by
  let g := prime_good_rows p hp
  let c : Coloring (ZMod p) 2 := fun _ => binaryColor
  have hC : GoodColors g c := fun j i u hne =>
    binaryColor_separates_transition hTwo hThree hFive j i (g.old j i) (g.new j i) u hne
  exact prime_field_shadow_gap_from_coloring p hp c hC

/-- The two-color construction applies to every prime in 31 modulo 120. -/
theorem prime_field_two_color_shadow_gap_of_progression (p : ℕ) [Fact p.Prime]
    (hp : p % 120 = 31) :
    ∃ H : Finset (Finset (ColoredVertex (ZMod p) 2)),
      (∀ e ∈ H, e.card = 3) ∧ ¬ H.HasRepeatedDisjointUnion ∧
      Fintype.card (ColoredVertex (ZMod p) 2) = 7*p ∧
      H.card = 10*p^2 + ((p-1)/2)*p ∧ (pairShadow H).card = 10*p^2 := by
  have hp7 : 7 ≤ p := by omega
  obtain ⟨hTwo,hThree,hFive⟩ := character_values_of_prime_progression p hp7 hp
  exact prime_field_two_color_shadow_gap p hp7 hTwo hThree hFive

/-- No universal linear additive correction to the pair-shadow inequality works. -/
theorem violates_linear_pair_shadow_slack (L N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N ≤ 17 * p ∧
      ∃ H : Finset (Finset (Vertex (ZMod p))),
        (∀ e ∈ H, e.card = 3) ∧ ¬ H.HasRepeatedDisjointUnion ∧
        (pairShadow H).card + L * (17 * p) < H.card := by
  obtain ⟨p,hL,hP⟩ := Nat.exists_infinite_primes (34 * L + N + 7)
  let _ : Fact p.Prime := ⟨hP⟩
  obtain ⟨H,hU,hR,_,hCard,hShadow⟩ := prime_field_quadratic_shadow_gap p (by omega)
  refine ⟨p,hP,by omega,H,hU,hR,?_⟩
  rw [hShadow,hCard,Nat.add_lt_add_iff_left]
  have h : 17 * L < (p - 1) / 2 := by omega
  calc
    L * (17 * p) = (17 * L) * p := by ring
    _ < ((p - 1) / 2) * p := Nat.mul_lt_mul_of_pos_right h hP.pos

#print axioms exists_permutation_coloring
#print axioms no_repeated_union_of_no_switch
#print axioms prime_field_quadratic_shadow_gap
#print axioms prime_field_two_color_shadow_gap_of_progression
#print axioms violates_linear_pair_shadow_slack

end Erdos643CompactShadow
