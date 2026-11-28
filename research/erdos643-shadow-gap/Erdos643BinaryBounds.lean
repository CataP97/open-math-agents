import Erdos643CompactShadow

/-! The two-color examples on numbered vertex sets and their quadratic gap. -/

namespace Erdos643CompactShadow

open Finset
open Erdos643ShadowGap (pairShadow)

private theorem no_repeated_union_mapped {U V : Type*} [DecidableEq U] [DecidableEq V]
    (f : U ↪ V) {H : Finset (Finset U)} (h : ¬H.HasRepeatedDisjointUnion) :
    ¬(H.map (mapEmbedding f).toEmbedding).HasRepeatedDisjointUnion := by
  rintro ⟨a,ha,b,hb,c,hc,d,hd,hab,hcd,heq,hab',hcd',hac,had,hbc,hbd⟩
  obtain ⟨A,hA,rfl⟩ := mem_map.mp ha
  obtain ⟨B,hB,rfl⟩ := mem_map.mp hb
  obtain ⟨C,hC,rfl⟩ := mem_map.mp hc
  obtain ⟨D,hD,rfl⟩ := mem_map.mp hd
  change A.map f ∪ B.map f = C.map f ∪ D.map f at heq
  have hEq : A ∪ B = C ∪ D := (mapEmbedding f).injective (by
    change (A ∪ B).map f = (C ∪ D).map f
    simpa only [map_union] using heq)
  apply h
  refine ⟨A,hA,B,hB,C,hC,D,hD,(disjoint_map f).mp hab,(disjoint_map f).mp hcd,hEq,?_,?_,?_,?_,?_,?_⟩
  all_goals
    rintro rfl
    contradiction

private theorem pairShadow_mapped {U V : Type*} [DecidableEq U] [DecidableEq V]
    (f : U ↪ V) (H : Finset (Finset U)) :
    pairShadow (H.map (mapEmbedding f).toEmbedding) = (pairShadow H).map (mapEmbedding f).toEmbedding := by
  ext P
  constructor
  · intro h
    obtain ⟨e,he,hP⟩ := mem_biUnion.mp h
    obtain ⟨E,hE,rfl⟩ := mem_map.mp he
    change P ∈ (E.map f).powersetCard 2 at hP
    rw [powersetCard_map] at hP
    obtain ⟨Q,hQ,rfl⟩ := mem_map.mp hP
    exact mem_map.mpr ⟨Q,mem_biUnion.mpr ⟨E,hE,hQ⟩,rfl⟩
  · intro h
    obtain ⟨Q,hQ,rfl⟩ := mem_map.mp h
    obtain ⟨E,hE,hQE⟩ := mem_biUnion.mp hQ
    refine mem_biUnion.mpr ⟨E.map f,mem_map.mpr ⟨E,hE,rfl⟩,?_⟩
    rw [powersetCard_map]
    exact mem_map.mpr ⟨Q,hQE,rfl⟩

theorem numbered_two_color_gap (p : ℕ) (hP : p.Prime) (hp : p % 120 = 31) :
    ∃ H : Finset (Finset (Fin (7*p))),
      (∀ e ∈ H, e.card = 3) ∧ ¬ H.HasRepeatedDisjointUnion ∧
      H.card = 10*p^2 + ((p-1)/2)*p ∧ (pairShadow H).card = 10*p^2 := by
  let : Fact p.Prime := ⟨hP⟩
  obtain ⟨H,hUniform,hGood,hSize,hCard,hShadow⟩ := prime_field_two_color_shadow_gap_of_progression p hp
  let f := (Fintype.equivFinOfCardEq hSize).toEmbedding
  refine ⟨H.map (mapEmbedding f).toEmbedding,?_,no_repeated_union_mapped f hGood,?_,?_⟩
  · intro E hE
    obtain ⟨e,he,rfl⟩ := mem_map.mp hE
    change (e.map f).card = 3
    simpa only [card_map] using hUniform e he
  · rw [card_map,hCard]
  · rw [pairShadow_mapped,card_map,hShadow]

/-- For any rational coefficient below 1/98 there are arbitrarily large
numbered examples exceeding the corresponding quadratic correction. -/
theorem explicit_quadratic_slack (A B N : ℕ) (hAB : 98*A < B) :
    ∃ p : ℕ, p.Prime ∧ N ≤ 7*p ∧ ∃ H : Finset (Finset (Fin (7*p))),
      (∀ e ∈ H, e.card = 3) ∧ ¬H.HasRepeatedDisjointUnion ∧
      B*(pairShadow H).card + A*(7*p)^2 < B*H.card := by
  obtain ⟨p,hp,hPrime,hMod⟩ := exists_prime_progression_gt (N+B+31)
  obtain ⟨H,hUniform,hGood,hCard,hShadow⟩ := numbered_two_color_gap p hPrime hMod
  refine ⟨p,hPrime,by omega,H,hUniform,hGood,?_⟩
  have hOdd : Odd p := hPrime.odd_of_ne_two (by omega)
  have hHalf : p = 2*((p-1)/2)+1 := by
    obtain ⟨t,ht⟩ := hOdd
    omega
  have hExpand : B*p = 2*(B*((p-1)/2))+B := calc
    B*p = B*(2*((p-1)/2)+1) := congrArg (fun t => B*t) hHalf
    _ = _ := by ring
  have hMul := Nat.mul_le_mul_right p (show 98*A+1 ≤ B by omega)
  rw [Nat.add_mul,one_mul] at hMul
  have hScale : 2*(A*(49*p)) = 98*A*p := by ring
  have hStrict : A*(49*p) < B*((p-1)/2) := by omega
  have hSq : A*(7*p)^2 = (A*(49*p))*p := by ring
  rw [hCard,hShadow,Nat.mul_add,Nat.add_lt_add_iff_left,hSq,← Nat.mul_assoc B ((p-1)/2) p]
  exact Nat.mul_lt_mul_of_pos_right hStrict hPrime.pos

#print axioms numbered_two_color_gap
#print axioms explicit_quadratic_slack

end Erdos643CompactShadow
