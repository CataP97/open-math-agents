import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-! Large intersections with translated progression templates for Erdős 142. -/

namespace Erdos142TranslateThinning

open Finset

/-- A translate of the template intersected with the ambient set,
using a nonnegative offset for the translation parameter. -/
def translateSlice (A S : Finset ℕ) (offset shift : ℕ) : Finset ℕ :=
  A.filter fun a => ∃ x ∈ S, a + offset = x + shift

/-- Each pair of points from the two sets is counted at one shift. -/
theorem sum_translate_card {A S : Finset ℕ} {N M : ℕ}
    (hA : A ⊆ Icc 1 N) (hS : S ⊆ Icc 1 M) :
    (∑ t ∈ Icc 1 (N + M - 1), (translateSlice A S M t).card) = A.card * S.card := by
  let shifts := Icc 1 (N + M - 1)
  let slice := translateSlice A S M
  have hPairs : (A ×ˢ S).card = (shifts.sigma (fun u => slice u)).card := by
    refine card_bij (fun p _ => (⟨M + p.1 - p.2, p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨ha, hx⟩ := mem_product.mp hp
      obtain ⟨ha0, haN⟩ := mem_Icc.mp (hA ha)
      obtain ⟨hx0, hxM⟩ := mem_Icc.mp (hS hx)
      have hShift : M + p.1 - p.2 ∈ shifts := mem_Icc.mpr ⟨by omega, by omega⟩
      have hSlice : p.1 ∈ slice (M + p.1 - p.2) :=
        mem_filter.mpr ⟨ha, ⟨p.2, hx, by omega⟩⟩
      exact mem_sigma.mpr ⟨hShift, hSlice⟩
    · intro p hp q hq he
      obtain ⟨_, hp2⟩ := mem_product.mp hp
      obtain ⟨_, hq2⟩ := mem_product.mp hq
      have hpM := (mem_Icc.mp (hS hp2)).2
      have hqM := (mem_Icc.mp (hS hq2)).2
      have hShift := congrArg (fun s : Σ _ : ℕ, ℕ => s.1) he
      have hFirst := congrArg (fun s : Σ _ : ℕ, ℕ => s.2) he
      change M + p.1 - p.2 = M + q.1 - q.2 at hShift
      change p.1 = q.1 at hFirst
      exact Prod.ext hFirst (by omega)
    · rintro ⟨t, a⟩ h
      obtain ⟨_, hSlice⟩ := mem_sigma.mp h
      obtain ⟨ha, x, hx, hEq⟩ := mem_filter.mp hSlice
      change a + M = x + t at hEq
      have hShift : M + a - x = t := by omega
      refine ⟨(a, x), mem_product.mpr ⟨ha, hx⟩, ?_⟩
      change (⟨M + a - x, a⟩ : Σ _ : ℕ, ℕ) = ⟨t, a⟩
      rw [hShift]
  calc
    _ = (shifts.sigma fun u => slice u).card := (card_sigma _ _).symm
    _ = (A ×ˢ S).card := hPairs.symm
    _ = _ := card_product _ _

/-- Double-count pairs from the two intervals to find a large intersection. -/
theorem exists_large_translate {A S : Finset ℕ} {N M : ℕ}
    (hN : 0 < N) (hM : 0 < M) (hA : A ⊆ Icc 1 N) (hS : S ⊆ Icc 1 M) :
    ∃ t ∈ Icc 1 (N + M - 1),
      A.card * S.card ≤ (N + M - 1) * (translateSlice A S M t).card := by
  let shifts := Icc 1 (N + M - 1)
  let slice := translateSlice A S M
  have hShifts : shifts.Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨t, ht, hMax⟩ := exists_max_image shifts (fun u => (slice u).card) hShifts
  refine ⟨t, ht, ?_⟩
  calc
    A.card * S.card = ∑ u ∈ shifts, (slice u).card := (sum_translate_card hA hS).symm
    _ ≤ ∑ _u ∈ shifts, (slice t).card := sum_le_sum hMax
    _ = (N + M - 1) * (slice t).card := by simp [shifts, Nat.card_Icc]

/-- Starts of three-term progressions with a given step. -/
def stepStarts (A : Finset ℕ) (d : ℕ) : Finset ℕ :=
  A.filter fun a => a + d ∈ A ∧ a + 2*d ∈ A

/-- Translating an intersection preserves the matching of all three terms. -/
theorem stepStarts_translate {A S : Finset ℕ} {offset shift d : ℕ} :
    stepStarts (translateSlice A S offset shift) d =
      translateSlice (stepStarts A d) (stepStarts S d) offset shift := by
  ext a
  constructor
  · intro ha
    obtain ⟨hFirst, hMiddle, hLast⟩ := mem_filter.mp ha
    obtain ⟨ha, x, hx, hEq⟩ := mem_filter.mp hFirst
    obtain ⟨haMid, y, hy, hEqMid⟩ := mem_filter.mp hMiddle
    obtain ⟨haLast, z, hz, hEqLast⟩ := mem_filter.mp hLast
    have hY : y = x + d := by omega
    have hZ : z = x + 2*d := by omega
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨ha, haMid, haLast⟩,
      ⟨x, mem_filter.mpr ⟨hx, hY ▸ hy, hZ ▸ hz⟩, hEq⟩⟩
  · intro ha
    obtain ⟨hFirst, x, hx, hEq⟩ := mem_filter.mp ha
    obtain ⟨ha, haMid, haLast⟩ := mem_filter.mp hFirst
    obtain ⟨hx, hxMid, hxLast⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨ha, ⟨x, hx, hEq⟩⟩,
      mem_filter.mpr ⟨haMid, ⟨x+d, hxMid, by omega⟩⟩,
      mem_filter.mpr ⟨haLast, ⟨x+2*d, hxLast, by omega⟩⟩⟩

/-- Disjoint spectra of positive steps give an intersection with no
three-term progression at a step divisible by the chosen modulus. -/
theorem filtered_triples_of_slice_empty {A S : Finset ℕ} {N offset shift m : ℕ}
    (hDisjoint : ∀ d, 0 < d → m ∣ d →
      ∀ a ∈ A, a + d ∈ A → a + 2*d ∈ A →
        ∀ x ∈ S, x + d ∈ S → x + 2*d ∈ S → False) :
    (((translateSlice A S offset shift) ×ˢ Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ translateSlice A S offset shift ∧
        p.1 + 2*p.2 ∈ translateSlice A S offset shift ∧ m ∣ p.2)).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hPair, hMiddle, hLast, hDiv⟩ := mem_filter.mp hp
  obtain ⟨hFirst, hStep⟩ := mem_product.mp hPair
  have hStart : p.1 ∈ stepStarts (translateSlice A S offset shift) p.2 :=
    mem_filter.mpr ⟨hFirst, hMiddle, hLast⟩
  rw [stepStarts_translate] at hStart
  obtain ⟨ha, x, hx, _⟩ := mem_filter.mp hStart
  obtain ⟨ha, haMid, haLast⟩ := mem_filter.mp ha
  obtain ⟨hx, hxMid, hxLast⟩ := mem_filter.mp hx
  exact hDisjoint p.2 (by have := (mem_Icc.mp hStep).1; omega) hDiv
    p.1 ha haMid haLast x hx hxMid hxLast

/-- A template with no shared modular three-term step gives the thinning
inequality in the assigned reduction at the stated finite density threshold. -/
theorem translated_template_criterion {A S : Finset ℕ} {N M L m k : ℕ}
    (hN : 0 < N) (hM : 0 < M) (hA : A ⊆ Icc 1 N) (hS : S ⊆ Icc 1 M)
    (hAn : A.Nonempty) (hSn : S.Nonempty) (hm : 0 < m) (hmk : m ≤ 12^k)
    (hDisjoint : ∀ d, 0 < d → m ∣ d →
      ∀ a ∈ A, a + d ∈ A → a + 2*d ∈ A →
        ∀ x ∈ S, x + d ∈ S → x + 2*d ∈ S → False)
    (hThreshold : A.card * 9^k * (N + M - 1)^2 ≤ L * N * S.card^2) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ m k : ℕ, 0 < m ∧ m ≤ 12^k ∧
      A.card^3 * 9^k * (B.card + ((B ×ˢ Icc 1 N).filter
        (fun p => p.1 + p.2 ∈ B ∧ p.1 + 2*p.2 ∈ B ∧ m ∣ p.2)).card)
        ≤ L * N * B.card^3 := by
  obtain ⟨t, _, hLarge⟩ := exists_large_translate hN hM hA hS
  let B := translateSlice A S M t
  have hNonempty : B.Nonempty := by
    apply card_pos.mp
    by_contra! h
    change A.card * S.card ≤ (N + M - 1) * B.card at hLarge
    simp [Nat.eq_zero_of_le_zero h] at hLarge
    exact hLarge.elim hAn.ne_empty hSn.ne_empty
  have hEmpty : ((B ×ˢ Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ B ∧ p.1 + 2*p.2 ∈ B ∧ m ∣ p.2)).card = 0 :=
    filtered_triples_of_slice_empty hDisjoint
  refine ⟨B, filter_subset _ _, hNonempty, m, k, hm, hmk, ?_⟩
  have hPositive : 0 < (N + M - 1)^2 := pow_pos (by omega) _
  have hBound : A.card^3 * 9^k ≤ L * N * B.card^2 := by
    apply Nat.le_of_mul_le_mul_right ?_ hPositive
    calc
      A.card^3 * 9^k * (N + M - 1)^2 =
          A.card^2 * (A.card * 9^k * (N + M - 1)^2) := by ring
      _ ≤ A.card^2 * (L * N * S.card^2) := Nat.mul_le_mul_left _ hThreshold
      _ = (L * N) * (A.card * S.card)^2 := by ring
      _ ≤ (L * N) * ((N + M - 1) * B.card)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hLarge _)
      _ = (L * N * B.card^2) * (N + M - 1)^2 := by ring
  rw [hEmpty, Nat.add_zero]
  calc
    A.card^3 * 9^k * B.card ≤ (L * N * B.card^2) * B.card :=
      Nat.mul_le_mul_right _ hBound
    _ = L * N * B.card^3 := by ring

#print axioms sum_translate_card
#print axioms exists_large_translate
#print axioms translated_template_criterion

end Erdos142TranslateThinning
