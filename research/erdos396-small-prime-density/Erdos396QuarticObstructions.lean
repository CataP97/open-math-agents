import Erdos396QuarticLargeFactors
import Erdos396ReversedAdjacentFactors

/-! The large-prime obstruction at the three reversed quartic offsets. -/

namespace Erdos396QuarticObstructions

open Finset
open Erdos396PolynomialPrimeDensity (quarticEndpoint square_mod_sixteen_of_odd)
open Erdos396QuarticLargeFactors (goodOffsets quartic_large_prime_at_good_offset)
open Erdos396ReversedAdjacentFactors (valuation_zero_of_large_prime)

/-- The offsets with a factorization from the difference of two squares. -/
def triangularOffsets : Finset ℕ := {0, 1, 3, 6, 10, 15}

/-- The triangular offsets where the larger raw factor is odd. -/
def oppositeOffsets (t : ℕ) : Finset ℕ := triangularOffsets \ goodOffsets t

theorem opposite_offsets_card (t : ℕ) : (oppositeOffsets t).card = 3 := by
  unfold oppositeOffsets goodOffsets
  split <;> decide

private theorem opposite_offset_parameters {t i : ℕ} (ht : Odd t) (htLarge : 11 ≤ t)
    (hi : i ∈ oppositeOffsets t) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 11 ∧ d^2 = 1 + 8 * i ∧ i ≤ 15 ∧
      (t^2 - 69 - 4 * d) % 16 = 0 ∧ (t^2 - 69 + 4 * d) % 16 = 8 := by
  have ht2 : 121 ≤ t^2 := Nat.pow_le_pow_left htLarge 2
  rcases square_mod_sixteen_of_odd ht with hOne | hNine
  · have hOffsets : oppositeOffsets t = {1, 6, 15} := by
      rw [oppositeOffsets, goodOffsets, if_pos hOne]
      decide
    rw [hOffsets] at hi
    simp at hi
    rcases hi with rfl | rfl | rfl
    · exact ⟨3, by decide, by decide, by decide, by decide, by omega, by omega⟩
    · exact ⟨7, by decide, by decide, by decide, by decide, by omega, by omega⟩
    · exact ⟨11, by decide, by decide, by decide, by decide, by omega, by omega⟩
  · have hOffsets : oppositeOffsets t = {0, 3, 10} := by
      rw [oppositeOffsets, goodOffsets, if_neg (by omega : t^2 % 16 ≠ 1)]
      decide
    rw [hOffsets] at hi
    simp at hi
    rcases hi with rfl | rfl | rfl
    · exact ⟨1, by decide, by decide, by decide, by decide, by omega, by omega⟩
    · exact ⟨5, by decide, by decide, by decide, by decide, by omega, by omega⟩
    · exact ⟨9, by decide, by decide, by decide, by decide, by omega, by omega⟩

theorem quartic_factors_at_opposite_offset {t i : ℕ} (ht : Odd t) (htLarge : 11 ≤ t)
    (hi : i ∈ oppositeOffsets t) :
    ∃ a b d : ℕ, 0 < a ∧ 0 < b ∧ 0 < d ∧ d ≤ 11 ∧ i ≤ 15 ∧
      Odd b ∧ b = 2 * a + d ∧ 8 * b ≤ t^2 ∧ quarticEndpoint t = a * b + i := by
  obtain ⟨d, hd, hd11, hdSq, hi15, hMinus, hPlus⟩ := opposite_offset_parameters ht htLarge hi
  let u := t^2 - 69
  let a := (u - 4 * d) / 16
  let b := (u + 4 * d) / 8
  have ht2 : 121 ≤ t^2 := Nat.pow_le_pow_left htLarge 2
  have hu : 52 ≤ u := by dsimp [u]; omega
  have hA : 16 * a + 4 * d = u := by
    change (u - 4 * d) % 16 = 0 at hMinus
    have hDiv := Nat.mod_add_div (u - 4 * d) 16
    rw [hMinus, zero_add] at hDiv
    omega
  have hB : 8 * b = u + 4 * d := by
    change (u + 4 * d) % 16 = 8 at hPlus
    have hRem : ((u + 4 * d) % 16) % 8 = 0 := by rw [hPlus]
    rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ (16 : ℕ))] at hRem
    have hDiv := Nat.mod_add_div (u + 4 * d) 8
    rw [hRem, zero_add] at hDiv
    exact hDiv
  have hBOdd : Odd b := by
    have hRem : (8 * b) % 16 = 8 := by rw [hB]; exact hPlus
    exact Nat.odd_iff.mpr (by omega)
  have hProduct : 128 * (a * b) + 16 * d^2 = u^2 := calc
    _ = (16 * a) * (8 * b) + (4 * d)^2 := by ring
    _ = (16 * a) * (u + 4 * d) + (4 * d)^2 := by rw [hB]
    _ = (16 * a + 4 * d)^2 := by rw [← hA]; ring
    _ = _ := by rw [hA]
  have hNumerator : u^2 - 16 = 128 * (a * b + i) := by omega
  have hEndpoint : quarticEndpoint t = a * b + i := by
    change (u^2 - 16) / 128 = a * b + i
    rw [hNumerator, Nat.mul_div_cancel_left _ (by decide)]
  have hSize : 8 * b ≤ t^2 := by dsimp [u] at hB; omega
  have hAPos : 0 < a := by
    by_contra! hNonpos
    have ha : a = 0 := by omega
    rw [ha, mul_zero, zero_add] at hA
    omega
  exact ⟨a, b, d, hAPos, hBOdd.pos, hd, hd11, hi15, hBOdd, by omega, hSize, hEndpoint⟩

/-- A sufficiently large prime at a reversed offset receives no carry. -/
theorem quartic_opposite_offset_no_supply {t i p : ℕ} (ht : Odd t) (htLarge : 11 ≤ t)
    (hi : i ∈ oppositeOffsets t) (hp : p.Prime) (hpLarge : 34 < p)
    (hSquare : 2 * t^2 < p^2) (hCube : t^4 < 64 * p^3)
    (hDiv : p ∣ quarticEndpoint t - i) :
    (quarticEndpoint t).centralBinom.factorization p = 0 := by
  obtain ⟨a, b, d, _, _, hd, hd11, hi15, hOdd, hBalance, hSize, hN⟩ :=
    quartic_factors_at_opposite_offset ht htLarge hi
  have hdSquare : d * b < p^2 := calc
    _ ≤ 11 * b := Nat.mul_le_mul_right b hd11
    _ ≤ 2 * t^2 := by omega
    _ < _ := hSquare
  have hbCube : b^2 < p^3 := by
    apply (Nat.mul_lt_mul_left (by decide : 0 < (64 : ℕ))).mp
    calc
      64 * b^2 = (8 * b)^2 := by ring
      _ ≤ (t^2)^2 := Nat.pow_le_pow_left hSize 2
      _ = t^4 := by rw [← pow_mul]
      _ < _ := hCube
  rw [hN, Nat.add_sub_cancel] at hDiv
  rw [hN]
  exact valuation_zero_of_large_prime hp hd hBalance hOdd hdSquare hbCube (by omega) hDiv

/-- For a prime in the large range that is demanded at a triangular offset,
supply is equivalent to the offset being in the supplying half of the six. -/
theorem quartic_triangular_offset_supply_iff {t i p : ℕ} (ht : Odd t) (htLarge : 11 ≤ t)
    (hi : i ∈ triangularOffsets) (hp : p.Prime) (hpLarge : 34 < p)
    (hSquare : 2 * t^2 < p^2) (hCube : t^4 < 64 * p^3)
    (hDiv : p ∣ quarticEndpoint t - i) :
    p ∣ (quarticEndpoint t).centralBinom ↔ i ∈ goodOffsets t := by
  constructor
  · intro hSupply
    by_contra hAway
    have hOpp : i ∈ oppositeOffsets t := mem_sdiff.mpr ⟨hi, hAway⟩
    have hVal := quartic_opposite_offset_no_supply ht htLarge hOpp hp hpLarge hSquare hCube hDiv
    have hPos := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero _) hSupply
    omega
  · intro hGood
    exact (quartic_large_prime_at_good_offset ht htLarge hGood hp hpLarge hSquare hDiv).1

theorem quartic_opposite_offset_obstruction {t i p : ℕ} (ht : Odd t) (htLarge : 11 ≤ t)
    (hi : i ∈ oppositeOffsets t) (hp : p.Prime) (hpLarge : 34 < p)
    (hSquare : 2 * t^2 < p^2) (hCube : t^4 < 64 * p^3)
    (hDiv : p ∣ quarticEndpoint t - i) :
    ¬ (quarticEndpoint t).descFactorial 18 ∣ (quarticEndpoint t).centralBinom := by
  intro hWindow
  obtain ⟨a, b, d, _, _, _, _, hi15, _, _, _, _⟩ := quartic_factors_at_opposite_offset ht htLarge hi
  have hTerm : quarticEndpoint t - i ∣ (quarticEndpoint t).descFactorial 18 := by
    rw [Nat.descFactorial_eq_prod_range]
    exact dvd_prod_of_mem (fun j => quarticEndpoint t - j) (mem_range.mpr (by omega))
  have hPos := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero _) (hDiv.trans (hTerm.trans hWindow))
  have hZero := quartic_opposite_offset_no_supply ht htLarge hi hp hpLarge hSquare hCube hDiv
  omega

/-- This example is below the general prime-power cofactor cutoff. -/
example : ¬ (quarticEndpoint 27).descFactorial 18 ∣ (quarticEndpoint 27).centralBinom :=
  quartic_opposite_offset_obstruction (i := 0) (p := 41) (by decide) (by decide)
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)

#print axioms quartic_factors_at_opposite_offset
#print axioms quartic_opposite_offset_no_supply
#print axioms quartic_triangular_offset_supply_iff
#print axioms quartic_opposite_offset_obstruction

end Erdos396QuarticObstructions
