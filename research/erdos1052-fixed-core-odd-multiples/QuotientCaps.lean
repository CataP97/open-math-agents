import QuotientForest
import Mathlib.Tactic.IntervalCases

/-! Bounds for the first two primes of a Mersenne path in the quotient. -/

namespace Erdos1052ExponentAntichain

open Finset

def weight (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)

theorem weight_nonneg (p : ℕ) : 0 ≤ weight p := by unfold weight; positivity

theorem one_le_B {p : ℕ} (hp : 2 ≤ p) : 1 ≤ B p := by
  have h : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
  exact (show (1 : ℚ) ≤ weight p by unfold weight; linarith).trans (one_add_le_B hp)

theorem standard_weight_step {p q : ℕ} (hp : p.Prime ∧ p ≠ 2)
    (hq : q.Prime ∧ q ≠ 2) (hd : q ∣ p + 1) : weight q * B p ≤ B q :=
  B_step hq.1.two_le (Nat.le_of_dvd (Nat.succ_pos p) (shift_dvd hq.1 hq.2 hp.1 hp.2 hd))

private theorem two_pow_odd_mod_three {k : ℕ} (hk : Odd k) : 2 ^ k % 3 = 2 := by
  obtain ⟨j, hj⟩ := hk
  have h : (4 : ℕ) ≡ 1 [MOD 3] := by decide
  have hm := (h.pow j).mul (Nat.ModEq.refl 2)
  simp only [one_pow, one_mul] at hm
  have he : (4 : ℕ) ^ j * 2 = 2 ^ k := by rw [hj, pow_succ, pow_mul]; norm_num
  rw [he] at hm
  exact hm

theorem mersenne_mod_three {p k : ℕ} (hk : Odd k) (h : p + 1 = 2 ^ k) :
    p % 3 = 1 := by
  have hm := two_pow_odd_mod_three hk
  rw [← h] at hm
  omega

theorem large_parent_of_no_double {s d : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (he : s * (∏ p ∈ P, (p + 1)) = 2 ^ d * ∏ p ∈ P, p)
    (hn3 : 3 ∉ P) {q p : ℕ} (hq : q ∈ P) (hm : q % 3 = 1)
    (hAbsent : 2 * q - 1 ∉ P) (hp : p ∈ P) (hd : q ∣ p + 1) : 8 * q ≤ p + 1 := by
  obtain ⟨j, hj⟩ := shift_dvd (hP q hq).1 (hP q hq).2 (hP p hp).1 (hP p hp).2 hd
  by_contra! h
  have hj1 : 1 ≤ j := by
    by_contra! small
    have hz : j = 0 := by omega
    simp [hz] at hj
  have hj4 : j < 4 := by
    by_contra! h4
    have hle := Nat.mul_le_mul_left (2 * q) h4
    rw [← hj] at hle
    omega
  interval_cases j
  · apply hAbsent
    have eq : p = 2 * q - 1 := by omega
    rwa [← eq]
  · have hd3 : 3 ∣ p := by omega
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (hP p hp).1).mp hd3
    exact hn3 (by rwa [eq])
  · have hd3 : 3 ∣ p + 1 := by omega
    exact hn3 (quotient_child_mem hP he (by decide) (by decide) hp hd3)

def capped (p : ℕ) : ℚ := weight p * B (8 * p - 1)

theorem cap_bounds {p : ℕ} (hp : 2 ≤ p) : weight p ≤ capped p ∧ capped p ≤ B p := by
  refine ⟨le_mul_of_one_le_right (weight_nonneg p) (one_le_B (by omega)), ?_⟩
  exact B_step hp (by omega)

theorem cap_step {p q : ℕ} (hq : 2 ≤ q) (hp : 8 * q ≤ p + 1) :
    weight q * B p ≤ capped q :=
  mul_le_mul_of_nonneg_left (B_anti (by omega) (by omega)) (weight_nonneg q)

theorem cap_formula {p : ℕ} (hp : 2 ≤ p) :
    capped p = (4 * ((p : ℚ) + 1)) / (4 * (p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (((8 * p - 1 : ℕ) : ℚ)) = 8 * (p : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 8 * p)]
    push_cast
    rfl
  have w : weight p = ((p : ℚ) + 1) / p := by
    rw [weight, add_div, div_self (by linarith : (p : ℚ) ≠ 0)]
  unfold capped B
  rw [w, e, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero (by linarith) (by linarith)) (by linarith)]
  ring

theorem tail_formula {x k : ℕ} (hx : 0 < x) (hk : 0 < k) :
    tail (k * x - 1) = 3 * (k : ℚ) * (x : ℚ) / (3 * (k : ℚ) * (x : ℚ) - 8) := by
  have h := congrArg (fun n : ℕ => (n : ℚ)) (Nat.sub_add_cancel (Nat.mul_pos hk hx))
  push_cast at h
  unfold tail
  rw [h, ← mul_assoc]

theorem tail_lt_lower {x : ℕ} (hx : 32 ≤ x) :
    tail (4 * x - 1) < (x : ℚ) ^ 2 / ((x : ℚ) ^ 2 - x + 1) := by
  have hx' : (32 : ℚ) ≤ x := by exact_mod_cast hx
  have hpos : (0 : ℚ) < x := by linarith
  have hden : (0 : ℚ) < (x : ℚ) ^ 2 - x + 1 := by nlinarith [sq_nonneg ((x : ℚ) - 1 / 2)]
  rw [tail_formula (by omega) (by decide)]
  norm_num
  rw [div_lt_div_iff₀ (by linarith) hden]
  nlinarith [mul_pos hpos (show (0 : ℚ) < (x : ℚ) - 3 by linarith)]

theorem cap_tail_lt_lower {x : ℕ} (hx : 32 ≤ x) :
    capped (2 * x - 1) * tail (8 * x - 1) < (x : ℚ) ^ 2 / ((x : ℚ) ^ 2 - x + 1) := by
  have hx' : (32 : ℚ) ≤ x := by exact_mod_cast hx
  have hden : (0 : ℚ) < (x : ℚ) ^ 2 - x + 1 := by nlinarith [sq_nonneg ((x : ℚ) - 1 / 2)]
  rw [cap_formula (by omega), tail_formula (by omega) (by decide)]
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * x)]
  push_cast
  have h1 : (4 * (2 * (x : ℚ) - 1 + 1)) / (4 * (2 * (x : ℚ) - 1) - 1) =
      (8 * (x : ℚ)) / (8 * x - 5) := by ring_nf
  have h2 : (3 * 8 * (x : ℚ)) / (3 * 8 * (x : ℚ) - 8) =
      (3 * (x : ℚ)) / (3 * x - 1) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]
    ring
  rw [h1, h2, div_mul_div_comm, div_lt_div_iff₀ (mul_pos (by linarith) (by linarith)) hden]
  nlinarith [mul_pos (show (0 : ℚ) < (x : ℚ) ^ 2 by positivity)
    (show (0 : ℚ) < (x : ℚ) - 19 by linarith)]

theorem second_cap_tail_lt_lower {x : ℕ} (hx : 32 ≤ x) :
    (weight (2 * x - 1) * capped (4 * x - 3)) * tail (32 * x - 1) <
      (x : ℚ) ^ 2 / ((x : ℚ) ^ 2 - x + 1) := by
  have hx' : (32 : ℚ) ≤ x := by exact_mod_cast hx
  have hden : (0 : ℚ) < (x : ℚ) ^ 2 - x + 1 := by nlinarith [sq_nonneg ((x : ℚ) - 1 / 2)]
  rw [cap_formula (by omega), tail_formula (by omega) (by decide), weight,
    Nat.cast_sub (by omega : 1 ≤ 2 * x), Nat.cast_sub (by omega : 3 ≤ 4 * x)]
  push_cast
  have h1 : (1 + 1 / (2 * (x : ℚ) - 1)) *
      ((4 * (4 * (x : ℚ) - 3 + 1)) / (4 * (4 * (x : ℚ) - 3) - 1)) =
        16 * (x : ℚ) / (16 * x - 13) := by
    have h : 1 + 1 / (2 * (x : ℚ) - 1) = 2 * (x : ℚ) / (2 * x - 1) := by
      calc
        _ = ((2 * (x : ℚ) - 1) + 1) / (2 * x - 1) := by
          rw [add_div, div_self (by linarith : (2 * (x : ℚ) - 1) ≠ 0)]
        _ = _ := by ring_nf
    rw [h, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (by linarith) (by linarith)) (by linarith)]
    ring
  have h2 : (3 * 32 * (x : ℚ)) / (3 * 32 * (x : ℚ) - 8) =
      (12 * (x : ℚ)) / (12 * x - 1) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]
    ring
  rw [h1, h2, div_mul_div_comm, div_lt_div_iff₀ (mul_pos (by linarith) (by linarith)) hden]
  nlinarith [mul_pos (show (0 : ℚ) < (x : ℚ) ^ 2 by positivity)
    (show (0 : ℚ) < 20 * (x : ℚ) - 179 by linarith)]

#print axioms Erdos1052ExponentAntichain.large_parent_of_no_double
#print axioms Erdos1052ExponentAntichain.tail_lt_lower
#print axioms Erdos1052ExponentAntichain.cap_tail_lt_lower
#print axioms Erdos1052ExponentAntichain.second_cap_tail_lt_lower

end Erdos1052ExponentAntichain
