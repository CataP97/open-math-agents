import TwoDescendants

/-! Reserve the already occupied targets before counting descendants. -/

namespace Erdos1052Repeated17

open Finset Erdos1052BinaryLayers

def occupied : Finset ℕ := {3,7,11,31}

def coreSuppliers : Finset ℕ := {11,13,43,61}

private theorem core_supplier {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : UniqueSeventeen n) (hCore : ∀ q∈coreSuppliers, q∣n) (hr : r∈occupied) :
    ∃ q, q∈n.primeFactors ∧ n.factorization q=1 ∧ q%32≠17 ∧ q%16≠9 ∧ r∣q+1 := by
  have data (q : ℕ) (hq : q∈coreSuppliers) (hp : q.Prime) (h2 : q≠2) (h17 : q≠17) :
      q∈n.primeFactors ∧ n.factorization q=1 :=
    ⟨Nat.mem_primeFactors.mpr ⟨hp,hCore q hq,hn.2.ne'⟩,odd_simple hn hu hp h2 h17 (hCore q hq)⟩
  have hr' : r=3 ∨ r=7 ∨ r=11 ∨ r=31 := by
    simpa only [occupied,mem_insert,mem_singleton] using hr
  rcases hr' with rfl | rfl | rfl | rfl
  · obtain ⟨h,v⟩ := data 11 (by decide) (by decide) (by decide) (by decide)
    exact ⟨11,h,v,by decide,by decide,by decide⟩
  · obtain ⟨h,v⟩ := data 13 (by decide) (by decide) (by decide) (by decide)
    exact ⟨13,h,v,by decide,by decide,by decide⟩
  · obtain ⟨h,v⟩ := data 43 (by decide) (by norm_num) (by decide) (by decide)
    exact ⟨43,h,v,by decide,by decide,by decide⟩
  · obtain ⟨h,v⟩ := data 61 (by decide) (by norm_num) (by decide) (by decide)
    exact ⟨61,h,v,by decide,by decide,by decide⟩

theorem descendant_avoids_occupied {n p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : UniqueSeventeen n) (hCore : ∀ q∈coreSuppliers, q∣n)
    (hp : p∈n.primeFactors) (hpv : n.factorization p=1) (hp17 : p%32=17)
    (hr : ReachesOutside n p r) : r∉occupied := by
  intro hrOcc
  obtain ⟨q,hq,hqv,hq32,hq16,hqr⟩ := core_supplier hn hu hCore hrOcc
  obtain ⟨_,hrP,hr2,hrV⟩ := outside_simple hn hu hr.1
  rcases hr.2 with hrD | ⟨s,hs,hs9,_,hsD⟩
  · have he := unique_supplier hn hrP hr2 hrV hq hp (successor_supply hqv hqr)
      (successor_supply hpv hrD)
    exact hq32 (he.symm ▸ hp17)
  · obtain ⟨hsN,_,_,hsv⟩ := outside_simple hn hu hs
    have he := unique_supplier hn hrP hr2 hrV hq hsN (successor_supply hqv hqr)
      (successor_supply hsv hsD)
    exact hq16 (he.symm ▸ hs9)

/-- Two distinct outside descendants per source can be chosen simultaneously.
The chosen descendants use neither a second source nor an occupied target. -/
theorem choose_descendants {n : ℕ} {U : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : UniqueSeventeen n) (hCore : ∀ q∈coreSuppliers, q∣n)
    (hU : ∀ p∈U, p∈n.primeFactors ∧ n.factorization p=1 ∧ p%32=17) :
    ∃ T : Finset ℕ, T ⊆ outside n \ occupied ∧ T.card=2*U.card := by
  classical
  have pick (p : ℕ) : ∃ S : Finset ℕ, p∉U ∨
      (S.card=2 ∧ ∀ r∈S, ReachesOutside n p r) := by
    by_cases h : p∈U
    · obtain ⟨hp,hv,h17⟩ := hU p h
      obtain ⟨r,s,hrs,hr,hs⟩ := two_descendants hn hu hp hv h17
      refine ⟨{r,s},Or.inr ⟨card_pair_eq_two_iff.mpr hrs,?_⟩⟩
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hr
      · exact hs
    · exact ⟨∅,Or.inl h⟩
  choose W hW using pick
  have properties (p : ℕ) (hp : p∈U) : (W p).card=2 ∧ ∀ r∈W p, ReachesOutside n p r :=
    (hW p).resolve_left (fun h => h hp)
  have hDisj : (U : Set ℕ).PairwiseDisjoint W := by
    intro p hp q hq hne
    apply disjoint_left.mpr
    intro r hrp hrq
    obtain ⟨hpN,hpV,hp17⟩ := hU p hp
    obtain ⟨hqN,hqV,hq17⟩ := hU q hq
    exact hne (root_of_descendant_unique hn hu hpN hpV (by omega) hqN hqV (by omega)
      ((properties p hp).2 r hrp) ((properties q hq).2 r hrq))
  refine ⟨U.biUnion W,?_,?_⟩
  · intro r hr
    obtain ⟨p,hp,hrp⟩ := mem_biUnion.mp hr
    obtain ⟨hpN,hpV,hp17⟩ := hU p hp
    have hd := (properties p hp).2 r hrp
    exact mem_sdiff.mpr ⟨hd.1,descendant_avoids_occupied hn hu hCore hpN hpV hp17 hd⟩
  · rw [card_biUnion hDisj]
    calc
      (∑ p∈U, (W p).card) = ∑ _p∈U, (2:ℕ) := sum_congr rfl (fun p hp => (properties p hp).1)
      _ = 2*U.card := by simp [Nat.mul_comm]

theorem twice_card_le_outside {n : ℕ} {U : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : UniqueSeventeen n) (hCore : ∀ q∈coreSuppliers, q∣n)
    (hU : ∀ p∈U, p∈n.primeFactors ∧ n.factorization p=1 ∧ p%32=17) :
    2*U.card ≤ (outside n \ occupied).card := by
  obtain ⟨T,hT,hCard⟩ := choose_descendants hn hu hCore hU
  exact hCard ▸ card_le_card hT

#print axioms descendant_avoids_occupied
#print axioms choose_descendants
#print axioms twice_card_le_outside

end Erdos1052Repeated17
