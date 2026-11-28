import Mathlib

/-! The sharp wrapping bound from counting distinct starting positions. -/

namespace Erdos142ShortArc

open Finset

/-- If both integer representatives of the cyclic step occur, every
nonterminal term starts in one of two intervals. Their combined
cardinality is at most 2L-p+2. Distinctness turns this into a span bound
without a short-arc hypothesis. -/
theorem span_of_distinct_wrapping {p d L : ℤ} {k : ℕ} {x : ℕ → ℤ}
    (hp : Odd p) (hk : 3 ≤ k)
    (hX : ∀ i < k, 0 ≤ x i ∧ x i ≤ L)
    (hInj : Set.InjOn x {i | i < k})
    (hStep : ∀ i, i+1 < k → x (i+1)-x i=d ∨ x (i+1)-x i=d-p)
    (hWrap : (∃ i, i+1 < k ∧ x (i+1)-x i=d) ∧ (∃ j, j+1 < k ∧ x (j+1)-x j=d-p)) :
    (p-1)/2 + (((k-1)/2 : ℕ) : ℤ) ≤ L := by
  obtain ⟨⟨i, hi, hiStep⟩, ⟨j, hj, hjStep⟩⟩ := hWrap
  have hLowWidth : 0 ≤ L-d := by
    have hFrom := (hX i (by omega)).1
    have hTo := (hX (i+1) hi).2
    omega
  have hHighWidth : p-d ≤ L := by
    have hFrom := (hX j (by omega)).2
    have hTo := (hX (j+1) hj).1
    omega
  let P := (range (k-1)).image x
  let A := Icc (0 : ℤ) (L-d)
  let B := Icc (p-d) L
  have hDistinct : Set.InjOn x (range (k-1) : Set ℕ) := by
    intro a ha b hb he
    have haK : a < k := (mem_range.mp ha).trans_le (Nat.sub_le k 1)
    have hbK : b < k := (mem_range.mp hb).trans_le (Nat.sub_le k 1)
    exact hInj haK hbK he
  have hCard : P.card = k-1 := by
    unfold P
    rw [card_image_of_injOn hDistinct, card_range]
  have hContained : P ⊆ A ∪ B := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    have hIdx := mem_range.mp ha
    have hToIdx : a+1<k := by omega
    have hFrom := hX a (by omega)
    have hTo := hX (a+1) hToIdx
    rcases hStep a hToIdx with hPos | hNeg
    · exact mem_union_left _ (mem_Icc.mpr ⟨hFrom.1, by omega⟩)
    · exact mem_union_right _ (mem_Icc.mpr ⟨by omega, hFrom.2⟩)
  have hCount : k-1 ≤ A.card+B.card := calc
    _ = P.card := hCard.symm
    _ ≤ (A ∪ B).card := card_le_card hContained
    _ ≤ _ := card_union_le A B
  have hA : (A.card : ℤ) = L-d+1 := by
    simpa only [A, sub_zero] using
      (Int.card_Icc_of_le (a := 0) (b := L-d) (by omega))
  have hB : (B.card : ℤ) = L+1-(p-d) :=
    Int.card_Icc_of_le (a := p-d) (b := L) (by omega)
  have hCountInt : ((k-1 : ℕ) : ℤ) ≤ (A.card : ℤ)+(B.card : ℤ) := by
    exact_mod_cast hCount
  rw [hA, hB] at hCountInt
  obtain ⟨m, hm⟩ := hp
  omega

#print axioms span_of_distinct_wrapping

end Erdos142ShortArc
