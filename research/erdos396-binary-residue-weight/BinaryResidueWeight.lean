import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-! Binary digit weights in residue classes with periodic powers of two. -/

namespace Erdos396BinaryResidueWeight

def weight (n : ℕ) : ℕ :=
  (Nat.digits 2 n).sum

/-- Appending a fixed-width low block adds its binary weight. -/
theorem weight_block {low high width : ℕ} (hLow : low < 2 ^ width) :
    weight (low + 2 ^ width * high) = weight low + weight high := by
  let lowDigits := Nat.digitsAppend 2 width low
  let highDigits := Nat.digits 2 high
  have hLen : lowDigits.length = width := Nat.length_digitsAppend (by decide) width hLow
  have hValue : Nat.ofDigits 2 (lowDigits ++ highDigits) = low + 2 ^ width * high := by
    rw [Nat.ofDigits_append, hLen]
    simp [lowDigits, highDigits, Nat.digitsAppend, Nat.ofDigits_append_replicate_zero,
      Nat.ofDigits_digits]
  have hDigits : ∀ digit ∈ lowDigits ++ highDigits, digit < 2 := by
    intro digit hDigit
    obtain h | h := List.mem_append.mp hDigit
    · exact Nat.lt_of_mem_digitsAppend (by decide) width digit h
    · exact Nat.digits_lt_base (by decide) h
  have hWeight : weight (Nat.ofDigits 2 (lowDigits ++ highDigits)) =
      (lowDigits ++ highDigits).sum :=
    Nat.sum_digits_ofDigits_eq_sum (by decide) ⟨rfl, hDigits⟩
  rw [← hValue, hWeight, List.sum_append]
  simp [lowDigits, highDigits, weight, Nat.digitsAppend]

private theorem weight_pow_two (exponent : ℕ) : weight (2 ^ exponent) = 1 := by
  let digits := List.replicate exponent 0 ++ [1]
  have hValue : Nat.ofDigits 2 digits = 2 ^ exponent := by
    simp [digits, Nat.ofDigits_append, Nat.ofDigits_replicate_zero, Nat.ofDigits_singleton]
  have hDigits : ∀ digit ∈ digits, digit < 2 := by
    intro digit h
    simp only [digits, List.mem_append, List.mem_replicate, List.mem_singleton] at h
    omega
  have hWeight : weight (Nat.ofDigits 2 digits) = digits.sum :=
    Nat.sum_digits_ofDigits_eq_sum (by decide) ⟨rfl, hDigits⟩
  rw [← hValue, hWeight]
  simp [digits]

def powersSum (exponents : List ℕ) : ℕ :=
  (exponents.map fun e => 2 ^ e).sum

private def placeInBlocks (period : ℕ) : List ℕ → ℕ
  | [] => 0
  | e :: rest => 2 ^ e + 2 ^ period * placeInBlocks period rest

private theorem placed_modEq {modulus period : ℕ}
    (hPeriod : 2 ^ period ≡ 1 [MOD modulus]) (exponents : List ℕ) :
    placeInBlocks period exponents ≡ powersSum exponents [MOD modulus] := by
  induction exponents with
  | nil => rfl
  | cons e rest ih =>
    simpa [placeInBlocks, powersSum] using (Nat.ModEq.refl (2 ^ e)).add (hPeriod.mul ih)

private theorem placed_weight_and_bound {period : ℕ} (exponents : List ℕ)
    (hSmall : ∀ e ∈ exponents, e < period) :
    weight (placeInBlocks period exponents) = exponents.length ∧
      placeInBlocks period exponents < 2 ^ (period * exponents.length) := by
  induction exponents with
  | nil => simp [placeInBlocks, weight]
  | cons e rest ih =>
    have hLow : 2 ^ e < 2 ^ period :=
      Nat.pow_lt_pow_right (by decide) (hSmall e (by simp))
    obtain ⟨hWeight, hBound⟩ := ih (fun j hj => hSmall j (List.mem_cons_of_mem _ hj))
    constructor
    · rw [placeInBlocks, weight_block hLow, weight_pow_two, hWeight, List.length_cons,
        Nat.add_comm]
    · calc
        placeInBlocks period (e :: rest) <
            2 ^ period * (placeInBlocks period rest + 1) := by
          rw [placeInBlocks, Nat.mul_add, Nat.mul_one, Nat.add_comm (2 ^ e)]
          exact Nat.add_lt_add_left hLow _
        _ ≤ 2 ^ period * 2 ^ (period * rest.length) :=
          Nat.mul_le_mul_left _ hBound
        _ = 2 ^ (period * (e :: rest).length) := by
          simp [List.length_cons, Nat.mul_succ, pow_add, Nat.mul_comm]

private theorem power_mod_period {modulus period : ℕ}
    (hPeriod : 2 ^ period ≡ 1 [MOD modulus]) (e : ℕ) :
    2 ^ e ≡ 2 ^ (e % period) [MOD modulus] := by
  conv_lhs => rw [← Nat.mod_add_div e period, pow_add, pow_mul]
  simpa using (Nat.ModEq.refl (2 ^ (e % period))).mul (hPeriod.pow (e / period))

private def occupied (start : ℕ) : List ℕ → List ℕ
  | [] => []
  | digit :: rest =>
    if digit = 1 then start :: occupied (start + 1) rest else occupied (start + 1) rest

private theorem occupied_weight_and_value (digits : List ℕ) (start : ℕ)
    (hDigits : ∀ digit ∈ digits, digit < 2) :
    (occupied start digits).length = digits.sum ∧
      powersSum (occupied start digits) = 2 ^ start * Nat.ofDigits 2 digits := by
  induction digits generalizing start with
  | nil => simp [occupied, powersSum, Nat.ofDigits]
  | cons digit rest ih =>
    have h : digit = 0 ∨ digit = 1 := by
      have := hDigits digit (by simp)
      omega
    obtain ⟨hLen, hValue⟩ := ih (start + 1) (fun d hd =>
      hDigits d (List.mem_cons_of_mem _ hd))
    rcases h with rfl | rfl
    · constructor
      · simp [occupied, hLen]
      · simp only [occupied, zero_ne_one, if_false, hValue, Nat.ofDigits_cons,
          zero_add, pow_succ, Nat.mul_assoc]
    · constructor
      · simp [occupied, hLen, Nat.add_comm]
      · change 2 ^ start + powersSum (occupied (start + 1) rest) = _
        rw [hValue, Nat.ofDigits_cons, pow_succ]
        ring

private theorem fold_modEq {modulus period : ℕ}
    (hPeriod : 2 ^ period ≡ 1 [MOD modulus]) (exponents : List ℕ) :
    powersSum exponents ≡ powersSum (exponents.map (· % period)) [MOD modulus] := by
  induction exponents with
  | nil => rfl
  | cons e rest ih =>
    exact (power_mod_period hPeriod e).add ih

/-- Every power-sum list lifts to separate binary blocks at its full weight. -/
theorem lifts_to_binary {modulus period residue count : ℕ}
    (hPeriod : 2 ^ period ≡ 1 [MOD modulus]) (exponents : List ℕ)
    (hLen : exponents.length = count) (hSmall : ∀ e ∈ exponents, e < period)
    (hResidue : powersSum exponents ≡ residue [MOD modulus]) :
    ∃ n < 2 ^ (period * count), n ≡ residue [MOD modulus] ∧ weight n = count := by
  obtain ⟨hWeight, hBound⟩ := placed_weight_and_bound exponents hSmall
  exact ⟨placeInBlocks period exponents, hLen ▸ hBound,
    (placed_modEq hPeriod exponents).trans hResidue, hLen ▸ hWeight⟩

/-- Fold binary positions modulo a period of the powers of two. -/
theorem decompose_binary_weight {modulus period : ℕ} (hPos : 0 < period)
    (hPeriod : 2 ^ period ≡ 1 [MOD modulus]) (n : ℕ) :
    ∃ exponents : List ℕ, exponents.length = weight n ∧
      (∀ e ∈ exponents, e < period) ∧ powersSum exponents ≡ n [MOD modulus] := by
  let exponents := occupied 0 (Nat.digits 2 n)
  obtain ⟨hLength, hValue⟩ :=
    occupied_weight_and_value (Nat.digits 2 n) 0 (fun _ => Nat.digits_lt_base (by decide))
  have hExact : powersSum exponents = n := by
    simpa [exponents, Nat.ofDigits_digits] using hValue
  refine ⟨exponents.map (· % period), ?_, ?_, ?_⟩
  · simpa only [List.length_map, exponents, weight] using hLength
  · intro e he
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
    exact Nat.mod_lt a hPos
  · simpa only [hExact] using (fold_modEq hPeriod exponents).symm

/-- The attainable weights are exactly the lengths of walks to the residue,
using edges obtained by adding one of the powers with exponent below the period. -/
theorem weight_iff_residue_walk {modulus period residue count : ℕ}
    (hPos : 0 < period) (hPeriod : 2 ^ period ≡ 1 [MOD modulus]) :
    (∃ n, n ≡ residue [MOD modulus] ∧ weight n = count) ↔
      ∃ exponents : List ℕ, exponents.length = count ∧
        (∀ e ∈ exponents, e < period) ∧ powersSum exponents ≡ residue [MOD modulus] := by
  constructor
  · rintro ⟨n, hn, hWeight⟩
    obtain ⟨es, hCount, hSmall, hResidue⟩ := decompose_binary_weight hPos hPeriod n
    exact ⟨es, hCount.trans hWeight, hSmall, hResidue.trans hn⟩
  · rintro ⟨es, hCount, hSmall, hResidue⟩
    obtain ⟨n, _, hn, hWeight⟩ := lifts_to_binary hPeriod es hCount hSmall hResidue
    exact ⟨n, hn, hWeight⟩

#print axioms weight_iff_residue_walk
#print axioms lifts_to_binary

end Erdos396BinaryResidueWeight
