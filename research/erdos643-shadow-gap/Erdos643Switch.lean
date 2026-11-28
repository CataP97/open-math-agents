import Mathlib
import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite

namespace Erdos643CompactShadow

open Finset

variable {V : Type*} [DecidableEq V]

/-- The two ways of matching two disjoint pairs to the same two apices. -/
structure Switch (Edge : Finset V → Prop) where
  x : V
  y : V
  P : Finset V
  Q : Finset V
  ne : x ≠ y
  cardP : P.card = 2
  cardQ : Q.card = 2
  disjoint : Disjoint P Q
  xP : x ∉ P
  xQ : x ∉ Q
  yP : y ∉ P
  yQ : y ∉ Q
  first : Edge (insert x P)
  second : Edge (insert y P)
  third : Edge (insert x Q)
  fourth : Edge (insert y Q)

def Switch.swapApices {Edge : Finset V → Prop} (s : Switch Edge) : Switch Edge where
  x := s.y
  y := s.x
  P := s.P
  Q := s.Q
  ne := s.ne.symm
  cardP := s.cardP
  cardQ := s.cardQ
  disjoint := s.disjoint
  xP := s.yP
  xQ := s.yQ
  yP := s.xP
  yQ := s.xQ
  first := s.second
  second := s.first
  third := s.fourth
  fourth := s.third

def Switch.swapPairs {Edge : Finset V → Prop} (s : Switch Edge) : Switch Edge where
  x := s.x
  y := s.y
  P := s.Q
  Q := s.P
  ne := s.ne
  cardP := s.cardQ
  cardQ := s.cardP
  disjoint := s.disjoint.symm
  xP := s.xQ
  xQ := s.xP
  yP := s.yQ
  yQ := s.yP
  first := s.third
  second := s.fourth
  third := s.first
  fourth := s.second

theorem Switch.disjoint_diag {Edge : Finset V → Prop} (s : Switch Edge) :
    Disjoint (insert s.x s.P) (insert s.y s.Q) := by
  simp [Finset.disjoint_insert_left,Finset.disjoint_insert_right,s.ne.symm,s.xQ,s.yP,s.disjoint]

theorem Switch.diag_union {Edge : Finset V → Prop} (s : Switch Edge) :
    insert s.x s.P ∪ insert s.y s.Q = insert s.y s.P ∪ insert s.x s.Q := by
  ext z
  simp only [mem_union,mem_insert]
  tauto

private theorem inter_card_lt_of_ne {A B : Finset V} (hA : A.card = 3)
    (hB : B.card = 3) (hNe : A ≠ B) : (A ∩ B).card < 3 := by
  by_contra! h
  have h1 : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (hA.symm ▸ h)
  have h2 : A ∩ B = B := eq_of_subset_of_card_le inter_subset_right (hB.symm ▸ h)
  exact hNe (h1.symm.trans h2)

private theorem card_inter_partition {A B C : Finset V} (hA : A ⊆ B ∪ C) (hBC : Disjoint B C) :
    (A ∩ B).card + (A ∩ C).card = A.card := by
  rw [← card_union_of_disjoint (hBC.mono inter_subset_right inter_subset_right),
    ← inter_union_distrib_left,inter_eq_left.mpr hA]

private theorem inter_partition {A B C : Finset V} (hA : A ⊆ B ∪ C) :
    (A ∩ B) ∪ (A ∩ C) = A := by
  rw [← inter_union_distrib_left, inter_eq_left.mpr hA]

private theorem switch_of_ordered_union {Edge : Finset V → Prop} {A B C D : Finset V}
    (hAE : Edge A) (hBE : Edge B) (hCE : Edge C) (hDE : Edge D)
    (hA : A.card = 3) (hB : B.card = 3) (hC : C.card = 3)
    (hab : Disjoint A B) (hcd : Disjoint C D) (hEq : A ∪ B = C ∪ D)
    (hAC : (A ∩ C).card = 2) : Nonempty (Switch Edge) := by
  have hAall : A ⊆ C ∪ D := hEq ▸ subset_union_left
  have hBall : B ⊆ C ∪ D := hEq ▸ subset_union_right
  have hCall : C ⊆ A ∪ B := hEq.symm ▸ subset_union_left
  have hDall : D ⊆ A ∪ B := hEq.symm ▸ subset_union_right
  have hPartA := card_inter_partition hAall hcd
  have hPartC := card_inter_partition hCall hab
  rw [inter_comm C A,inter_comm C B] at hPartC
  have hAD : (A ∩ D).card = 1 := by omega
  have hBC : (B ∩ C).card = 1 := by omega
  have hPartB := card_inter_partition hBall hcd
  have hBD : (B ∩ D).card = 2 := by omega
  obtain ⟨x,hx⟩ := card_eq_one.mp hAD
  obtain ⟨y,hy⟩ := card_eq_one.mp hBC
  have hX : x ∈ A ∩ D := by simp [hx]
  have hY : y ∈ B ∩ C := by simp [hy]
  have hxA := (mem_inter.mp hX).1
  have hxD := (mem_inter.mp hX).2
  have hyB := (mem_inter.mp hY).1
  have hyC := (mem_inter.mp hY).2
  have hAP : insert x (A ∩ C) = A := by
    rw [← singleton_union,← hx,union_comm,inter_partition hAall]
  have hBQ : insert y (B ∩ D) = B := by
    rw [← singleton_union,← hy,inter_partition hBall]
  have hCP : insert y (A ∩ C) = C := by
    rw [← singleton_union,← hy,inter_comm B C,inter_comm A C,union_comm,inter_partition hCall]
  have hDQ : insert x (B ∩ D) = D := by
    rw [← singleton_union,← hx,inter_comm A D,inter_comm B D,inter_partition hDall]
  refine ⟨⟨x,y,A ∩ C,B ∩ D,?_,hAC,hBD,hab.mono inter_subset_left inter_subset_left,
    ?_,?_,?_,?_,by rwa [hAP],by rwa [hCP],by rwa [hDQ],by rwa [hBQ]⟩⟩
  · intro e
    exact disjoint_left.mp hab hxA (e ▸ hyB)
  · exact fun h => disjoint_left.mp hcd (mem_inter.mp h).2 hxD
  · exact fun h => disjoint_left.mp hab hxA (mem_inter.mp h).1
  · exact fun h => disjoint_left.mp hab (mem_inter.mp h).1 hyB
  · exact fun h => disjoint_left.mp hcd hyC (mem_inter.mp h).2

theorem no_repeated_union_of_no_switch {H : Finset (Finset V)}
    (hUniform : ∀ e ∈ H, e.card = 3) (hNo : ∀ _ : Switch (· ∈ H), False) :
    ¬ H.HasRepeatedDisjointUnion := by
  rintro ⟨A,hAE,B,hBE,C,hCE,D,hDE,hab,hcd,hEq,-,-,hac,had,-,-⟩
  have hA := hUniform A hAE
  have hB := hUniform B hBE
  have hC := hUniform C hCE
  have hD := hUniform D hDE
  have hPartA := card_inter_partition (show A ⊆ C ∪ D from hEq ▸ subset_union_left) hcd
  have hAC := inter_card_lt_of_ne hA hC hac
  have hAD := inter_card_lt_of_ne hA hD had
  by_cases h : (A ∩ C).card = 2
  · obtain ⟨s⟩ := switch_of_ordered_union hAE hBE hCE hDE hA hB hC hab hcd hEq h
    exact hNo s
  · have hh : (A ∩ D).card = 2 := by omega
    obtain ⟨s⟩ := switch_of_ordered_union hAE hBE hDE hCE hA hB hD hab hcd.symm
      (hEq.trans (union_comm C D)) hh
    exact hNo s

def Switch.mapPredicate {E G : Finset V → Prop} (s : Switch E)
    (h : ∀ T, E T → G T) : Switch G :=
  ⟨s.x,s.y,s.P,s.Q,s.ne,s.cardP,s.cardQ,s.disjoint,s.xP,s.xQ,s.yP,s.yQ,
    h _ s.first,h _ s.second,h _ s.third,h _ s.fourth⟩

end Erdos643CompactShadow
