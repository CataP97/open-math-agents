import DigitNorm
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Prod

/-! A bounded-digit sufficient condition for the conclusion of the triadic step. -/

namespace Erdos142DigitNorm

open Finset

theorem bounded_digit_budget {N L b D d : ℕ} {A : Finset ℕ}
    (base : 2 * D < b) (digits : ∀ x ∈ A, boundedDigits b D d x) (hA : A.Nonempty)
    (budget : (d * D^2 + 1)^2 * A.card ≤ L * N) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ m k r : ℕ, 0 < m ∧ m ≤ 12^k ∧
      ∃ selectors : Fin r → ℕ → ℕ,
        (∀ u i, 3^i ≤ selectors u i ∧ selectors u i < 3^(i+1)) ∧
        A.card^3 * 9^k * 16^r * (B.card + ((B ×ˢ Icc 1 N).filter
          (fun p => p.1+p.2 ∈ B ∧ p.1+2*p.2 ∈ B ∧ m ∣ p.2 ∧
            ∀ u, p.2 ≠ selectors u (Nat.log 3 p.2))).card) ≤ L*N*B.card^3 := by
  obtain ⟨B, sub, ne, free, retained⟩ := large_norm_layer base digits hA
  let S := d * D^2 + 1
  have squared : A.card^2 ≤ S^2 * B.card^2 := by
    exact (Nat.pow_le_pow_left retained 2).trans_eq (mul_pow S B.card 2)
  have plain_budget : A.card^3 * B.card ≤ L*N*B.card^3 := calc
    _ = (A.card^2 * A.card) * B.card := by ring
    _ ≤ ((S^2 * B.card^2) * A.card) * B.card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ squared)
    _ = (S^2 * A.card) * B.card^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ budget
  let selectors : Fin 0 → ℕ → ℕ := Fin.elim0
  have empty : ((B ×ˢ Icc 1 N).filter (fun p =>
      p.1+p.2 ∈ B ∧ p.1+2*p.2 ∈ B ∧ 1 ∣ p.2 ∧
        ∀ u, p.2 ≠ selectors u (Nat.log 3 p.2))) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨inside, middle, last, _, _⟩ := mem_filter.mp hp
    obtain ⟨first, step⟩ := mem_product.mp inside
    exact free p.1 p.2 (mem_Icc.mp step).1 first middle last
  refine ⟨B, sub, ne, 1, 0, 0, Nat.one_pos, by decide, selectors, ?_, ?_⟩
  · intro u
    exact Fin.elim0 u
  · rw [empty]
    simpa using plain_budget

#print axioms Erdos142DigitNorm.bounded_digit_budget

end Erdos142DigitNorm
