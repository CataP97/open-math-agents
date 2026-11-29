import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2

/-! The bounded-digit case of the triadic estimate can be discharged by a constant squared
digit layer. The residual hypothesis has an additional exclusion of that case. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R4

open Finset

def H1 : Prop :=
  ∀ L N b D d (A : Finset ℕ), A.Nonempty → 2*D < b →
    (∀ x ∈ A, x < b^d ∧ ∀ i < d, (x / b^i) % b ≤ D) →
    (d*D^2+1)^2 * A.card ≤ L*N →
    ∃ B ⊆ A, B.Nonempty ∧
      (∀ a t : ℕ, 0 < t → a ∈ B → a+t ∈ B → a+2*t ∉ B) ∧
      A.card^3 ≤ L*N*B.card^2

def H2 : Prop :=
  ∃ L : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N*(A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    N < ((A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card →
    N*A.card < ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 →
    (¬ ∃ b D d : ℕ, 2*D < b ∧
      (∀ x ∈ A, x < b^d ∧ ∀ i < d, (x / b^i) % b ≤ D) ∧
      (d*D^2+1)^2 * A.card ≤ L*N) →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ m k r : ℕ, 0 < m ∧ m ≤ 12^k ∧
      ∃ selectors : Fin r → ℕ → ℕ,
        (∀ u i, 3^i ≤ selectors u i ∧ selectors u i < 3^(i+1)) ∧
        A.card^3 * 9^k * 16^r * (B.card + ((B ×ˢ Icc 1 N).filter
          (fun p => p.1+p.2 ∈ B ∧ p.1+2*p.2 ∈ B ∧ m ∣ p.2 ∧
            ∀ u, p.2 ≠ selectors u (Nat.log 3 p.2))).card) ≤ L*N*B.card^3

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2.H2 := by
  intro subcase remainder
  obtain ⟨L, rest⟩ := remainder
  refine ⟨L, ?_⟩
  intro N A hN sub free interval many sumset
  by_cases h : ∃ b D d : ℕ, 2*D < b ∧
      (∀ x ∈ A, x < b^d ∧ ∀ i < d, (x / b^i) % b ≤ D) ∧
      (d*D^2+1)^2 * A.card ≤ L*N
  · obtain ⟨b, D, d, base, digits, budget⟩ := h
    have nonempty : A.Nonempty := by
      by_contra! hn
      rw [hn] at many
      simpa using many
    obtain ⟨B, subset, ne, quiet, cost⟩ := subcase L N b D d A nonempty base digits budget
    let selectors : Fin 0 → ℕ → ℕ := Fin.elim0
    have empty : ((B ×ˢ Icc 1 N).filter (fun p =>
        p.1+p.2 ∈ B ∧ p.1+2*p.2 ∈ B ∧ 1 ∣ p.2 ∧
          ∀ u, p.2 ≠ selectors u (Nat.log 3 p.2))) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨inside, middle, last, _, _⟩ := mem_filter.mp hp
      obtain ⟨first, step⟩ := mem_product.mp inside
      exact quiet p.1 p.2 (mem_Icc.mp step).1 first middle last
    refine ⟨B, subset, ne, 1, 0, 0, Nat.one_pos, by decide, selectors, ?_, ?_⟩
    · intro u
      exact Fin.elim0 u
    · rw [empty]
      simpa [pow_succ, mul_assoc] using Nat.mul_le_mul_right B.card cost
  · exact rest N A hN sub free interval many sumset h

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R4
