import SquareShiftPacking

/-! A bound expressed in the number of recipients, with no prime input data. -/

namespace Erdos1052SquareShifts

open Finset

def smallestOddProduct (m : ℕ) : ℕ := ∏ i ∈ range m, (2 * i + 3)

private theorem card_le_half_max {P : Finset ℕ} {b : ℕ} (hmax : ∀ p ∈ P, p ≤ b)
    (hP : ∀ p ∈ P, Odd p ∧ 3 ≤ p) : P.card ≤ b / 2 := by
  have hinj : Set.InjOn (fun p : ℕ => p / 2) (P : Set ℕ) := by
    intro p hp q hq h
    change p ∈ P at hp
    change q ∈ P at hq
    obtain ⟨i, hi⟩ := (hP p hp).1
    obtain ⟨j, hj⟩ := (hP q hq).1
    change p / 2 = q / 2 at h
    omega
  have hsub : P.image (fun p : ℕ => p / 2) ⊆ Icc 1 (b / 2) := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
    exact mem_Icc.mpr ⟨by have := (hP p hp).2; omega, Nat.div_le_div_right (hmax p hp)⟩
  have hC := card_le_card hsub
  rw [card_image_of_injOn hinj, Nat.card_Icc] at hC
  omega

theorem card_product_lower (P : Finset ℕ) (hP : ∀ p ∈ P, Odd p ∧ 3 ≤ p) :
    smallestOddProduct P.card ≤ primeProduct P := by
  induction P using Finset.strongInduction with
  | H P ih =>
    by_cases hn : P.Nonempty
    · let b := P.max' hn
      have hb : b ∈ P := max'_mem _ hn
      have hmax : ∀ p ∈ P, p ≤ b := fun p hp => le_max' P p hp
      have hcard := card_le_half_max hmax hP
      obtain ⟨i, hi⟩ := (hP b hb).1
      have hB : 2 * P.card + 1 ≤ b := by omega
      have hC := card_erase_add_one hb
      have hR := ih (P.erase b) (erase_ssubset hb) (fun p hp => hP p (mem_of_mem_erase hp))
      have hStep : smallestOddProduct P.card =
          (2 * P.card + 1) * smallestOddProduct (P.erase b).card := by
        nth_rw 1 [← hC]
        unfold smallestOddProduct
        rw [prod_range_succ]
        have h : 2 * (P.erase b).card + 3 = 2 * P.card + 1 := by omega
        rw [h, mul_comm]
      rw [hStep, primeProduct, ← mul_prod_erase P (fun p : ℕ => p) hb]
      exact Nat.mul_le_mul hB hR
    · rw [not_nonempty_iff_eq_empty.mp hn]
      simp [smallestOddProduct, primeProduct]

theorem cardinality_bound {n : ℕ} {P D : Finset ℕ} (h : SupplySets n P D)
    (hn : 0 < n) (hb : Balance n) (hP : P.Nonempty) :
    2 ^ n.factorization 2 * smallestOddProduct P.card ^ 2 *
      (2 * smallestOddProduct P.card ^ 2 - 1) * 3 ≤ n := by
  let r := P.min' hP
  have hr : r ∈ P := min'_mem _ hP
  have hmin : ∀ p ∈ P, r ≤ p := fun p hp => min'_le P p hp
  have hge3 (p : ℕ) (hp : p ∈ P) : 3 ≤ p := by
    obtain ⟨hp', hne⟩ := h.primeRecipient p hp
    have := hp'.two_le
    omega
  have hprod := card_product_lower P (fun p hp => ⟨h.recipient_odd p hp, hge3 p hp⟩)
  have hSq := Nat.pow_le_pow_left hprod 2
  have hGap := Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hSq) 1
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hSq) hGap) (hge3 r hr)).trans
    (h.packing_bound hn hb hr hmin)

#print axioms Erdos1052SquareShifts.card_product_lower
#print axioms Erdos1052SquareShifts.cardinality_bound

end Erdos1052SquareShifts
