import Erdos396PrimePowerBlocks
import Mathlib.Data.Nat.Factorization.Basic

/-! Large-prime transfer between a fixed pattern product and its centered terms. -/

namespace Erdos396UnitStepCorrelations

open Finset

def patternProduct (offsets : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ i ∈ offsets, (n - i)

def pointSuccess (n : ℕ) : Prop := n ∣ n.centralBinom

def patternSuccess (offsets : Finset ℕ) (n : ℕ) : Prop :=
  patternProduct offsets n ∣ n.centralBinom

def centeredSuccess (offsets : Finset ℕ) (n : ℕ) : Prop :=
  ∀ i ∈ offsets, pointSuccess (n - i)

private theorem factorization_le_of_prime_bounds {a b : ℕ}
    (h : ∀ p : ℕ, p.Prime → a.factorization p ≤ b.factorization p) :
    a.factorization ≤ b.factorization := by
  intro p
  by_cases hp : p.Prime
  · exact h p hp
  · rw [Nat.factorization_eq_zero_of_not_prime a hp]
    exact Nat.zero_le _

theorem nonzero_pattern {offsets : Finset ℕ} {n w : ℕ}
    (hOffsets : offsets ⊆ range w) (hn : w ≤ n) :
    patternProduct offsets n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  have := mem_range.mp (hOffsets hi)
  omega

/-- A prime larger than the width divides at most one term. -/
private theorem unique_offset {p w n i j : ℕ} (hn : w ≤ n) (hp : w < p)
    (hi : i < w) (hj : j < w) (hiDiv : p ∣ n-i) (hjDiv : p ∣ n-j) : i = j := by
  by_contra! hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hd : p ∣ j-i := by
      simpa only [show (n-i)-(n-j)=j-i by omega] using Nat.dvd_sub hiDiv hjDiv
    have := Nat.le_of_dvd (show 0 < j-i by omega) hd
    omega
  · have hd : p ∣ i-j := by
      simpa only [show (n-j)-(n-i)=i-j by omega] using Nat.dvd_sub hjDiv hiDiv
    have := Nat.le_of_dvd (show 0 < i-j by omega) hd
    omega

/-- If p divides the term at i and doubling i cannot carry, the endpoint and
the point at i have the same p-adic binomial supply. -/
theorem center_supply {p n i : ℕ} (hp : p.Prime) (hi : i ≤ n) (hDouble : 2*i < p)
    (hDiv : p ∣ n-i) :
    n.centralBinom.factorization p = (n-i).centralBinom.factorization p := by
  obtain ⟨q, hq⟩ := hDiv
  have hWrite : n = p*q+i := by omega
  have hEnd := Erdos396PrimePowerBlocks.central_binomial_small_offset hp
    (e := 1) (m := q) (by decide) hDouble
  have hCenter := Erdos396PrimePowerBlocks.central_binomial_small_offset
    (i := 0) hp (e := 1) (m := q) (by decide) (by simpa using hp.pos)
  conv_lhs => rw [hWrite]
  rw [hq]
  exact (by simpa only [pow_one] using hEnd :
    (p*q+i).centralBinom.factorization p = q.centralBinom.factorization p).trans
    (by simpa only [pow_one, add_zero] using hCenter.symm)

/-- For a large prime and any offset pattern in the window, the product
test at the endpoint is exactly the conjunction of centered tests. -/
theorem large_prime_iff {offsets : Finset ℕ} {p w n : ℕ}
    (hOffsets : offsets ⊆ range w) (hn : w ≤ n) (hp : p.Prime) (hLarge : 2*w < p) :
    (patternProduct offsets n).factorization p ≤ n.centralBinom.factorization p ↔
      ∀ i ∈ offsets, (n-i).factorization p ≤ (n-i).centralBinom.factorization p := by
  unfold patternProduct
  rw [Nat.factorization_prod_apply (fun i hi => by
    have := mem_range.mp (hOffsets hi)
    omega)]
  by_cases h : ∃ i ∈ offsets, p ∣ n-i
  · obtain ⟨i, hi, hiDiv⟩ := h
    have hOther (j : ℕ) (hj : j ∈ offsets) (hne : j ≠ i) :
        (n-j).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hjDvd =>
        hne (unique_offset hn (by omega) (mem_range.mp (hOffsets hj))
          (mem_range.mp (hOffsets hi)) hjDvd hiDiv)
    rw [sum_eq_single_of_mem i hi hOther, center_supply hp (by
      have := mem_range.mp (hOffsets hi)
      omega) (by
      have := mem_range.mp (hOffsets hi)
      omega) hiDiv]
    constructor
    · intro hSupply j hj
      by_cases hji : j = i
      · rwa [hji]
      · rw [hOther j hj hji]
        exact Nat.zero_le _
    · exact fun hSupply => hSupply i hi
  · have hZero (i : ℕ) (hi : i ∈ offsets) : (n-i).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hd => h ⟨i, hi, hd⟩)
    rw [Finset.sum_eq_zero hZero]
    exact iff_of_true (Nat.zero_le _) (by
      intro i hi
      rw [hZero i hi]
      exact Nat.zero_le _)

theorem pattern_dvd_full {offsets : Finset ℕ} {n w : ℕ} (hOffsets : offsets ⊆ range w) :
    patternProduct offsets n ∣ n.descFactorial w := by
  rw [patternProduct, Nat.descFactorial_eq_prod_range]
  exact ⟨∏ i ∈ range w \ offsets, (n-i), by rw [Nat.mul_comm, Finset.prod_sdiff hOffsets]⟩

/-- Two-sided pointwise comparison under just the small-prime tests. -/
theorem pattern_iff_centered {offsets : Finset ℕ} {n w : ℕ}
    (hOffsets : offsets ⊆ range w) (hn : w ≤ n)
    (hWindow : ∀ p : ℕ, p.Prime → p ≤ 2*w →
      (n.descFactorial w).factorization p ≤ n.centralBinom.factorization p)
    (hPoints : ∀ i ∈ offsets, ∀ p : ℕ, p.Prime → p ≤ 2*w →
      (n-i).factorization p ≤ (n-i).centralBinom.factorization p) :
    patternSuccess offsets n ↔ centeredSuccess offsets n := by
  constructor
  · intro hPattern i hi
    have hterm : n-i ≠ 0 := by
      have := mem_range.mp (hOffsets hi)
      omega
    apply (Nat.factorization_le_iff_dvd hterm (Nat.centralBinom_ne_zero _)).mp
    apply factorization_le_of_prime_bounds
    intro p hp
    by_cases hSmall : p ≤ 2*w
    · exact hPoints i hi p hp hSmall
    · have hLarge := large_prime_iff hOffsets hn hp (Nat.lt_of_not_ge hSmall)
      exact (hLarge.mp ((Nat.factorization_le_iff_dvd
        (nonzero_pattern hOffsets hn) (Nat.centralBinom_ne_zero _)).mpr hPattern p)) i hi
  · intro hCentered
    apply (Nat.factorization_le_iff_dvd (nonzero_pattern hOffsets hn)
      (Nat.centralBinom_ne_zero _)).mp
    apply factorization_le_of_prime_bounds
    intro p hp
    by_cases hSmall : p ≤ 2*w
    · have hSub := (Nat.factorization_le_iff_dvd (nonzero_pattern hOffsets hn)
        (Nat.descFactorial_pos.mpr hn).ne').mpr (pattern_dvd_full (n := n) hOffsets)
      exact (hSub p).trans (hWindow p hp hSmall)
    · apply (large_prime_iff hOffsets hn hp (Nat.lt_of_not_ge hSmall)).mpr
      intro i hi
      have hterm : n-i ≠ 0 := by
        have := mem_range.mp (hOffsets hi)
        omega
      exact (Nat.factorization_le_iff_dvd hterm (Nat.centralBinom_ne_zero _)).mpr
        (hCentered i hi) p

#print axioms center_supply
#print axioms large_prime_iff
#print axioms pattern_iff_centered

end Erdos396UnitStepCorrelations
