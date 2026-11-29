import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A binary digit condition leaves at most one missing bit in the first possible shell. -/

namespace Erdos396FirstShell

open Finset

def weight (n : ℕ) : ℕ := (Nat.digits 2 n).sum

theorem weight_bitIndices (n : ℕ) : weight n = n.bitIndices.length := by
  induction n using Nat.binaryRec with
  | zero => simp [weight]
  | bit b n ih =>
    cases b
    · by_cases hn : n = 0
      · subst n
        simp [weight]
      rw [Nat.bit_false, Nat.bitIndices_two_mul, List.length_map, ← ih]
      unfold weight
      rw [Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < 2 * n)]
      simp
    · rw [Nat.bit_true, Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map, ← ih]
      unfold weight
      rw [Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < 2 * n + 1)]
      rw [show (2*n+1)%2 = 1 by omega, show (2*n+1)/2 = n by omega]
      simp [Nat.add_comm]

theorem weight_card (n : ℕ) : n.bitIndices.toFinset.card = weight n := by
  rw [List.toFinset_card_of_nodup Nat.bitIndices_nodup, weight_bitIndices]

def demand (w : ℕ) : ℕ := w - weight w

theorem demand_eq_valuation (w : ℕ) : demand w = w.factorial.factorization 2 := by
  have h := Nat.sub_one_mul_factorization_factorial (n := w) Nat.prime_two
  simpa [demand, weight] using h.symm

/-- Legendre's formula at two gives the binary weight of the endpoint. -/
theorem central_binomial_binary_valuation (n : ℕ) :
    n.centralBinom.factorization 2 = weight n := by
  have hProd : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
    rwa [show 2 * n - n = n by omega] at h
  have hVal := congrArg (fun k : ℕ => k.factorization 2) hProd
  simp only [Nat.factorization_mul (mul_ne_zero (Nat.centralBinom_ne_zero n) n.factorial_ne_zero)
    n.factorial_ne_zero, Nat.factorization_mul (Nat.centralBinom_ne_zero n)
    n.factorial_ne_zero, Finsupp.add_apply] at hVal
  have hDouble : (2 * n).factorial.factorization 2 = n.factorial.factorization 2 + n :=
    Nat.factorization_factorial_mul Nat.prime_two
  have hLegendre := Nat.sub_one_mul_factorization_factorial (n := n) Nat.prime_two
  have hLe := Nat.digit_sum_le 2 n
  simp only [Nat.reduceSub, one_mul] at hLegendre
  unfold weight
  omega

theorem binary_demand_le {n w : ℕ} (h : n.descFactorial w ∣ n.centralBinom) :
    demand w ≤ weight n := by
  rw [demand_eq_valuation, ← central_binomial_binary_valuation]
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp
    ((Nat.ordProj_dvd w.factorial 2).trans ((Nat.factorial_dvd_descFactorial n w).trans h))

theorem binary_test {n w : ℕ} (h : w ≤ n) :
    (n.descFactorial w).factorization 2 ≤ n.centralBinom.factorization 2 ↔
      w + weight (n - w) ≤ 2 * weight n := by
  have eq := congrArg (fun k : ℕ => k.factorization 2) (Nat.factorial_mul_descFactorial h)
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.descFactorial_pos.mpr h).ne',
    Finsupp.add_apply] at eq
  rw [central_binomial_binary_valuation]
  have h1 := demand_eq_valuation n
  have h2 := demand_eq_valuation (n - w)
  have s1 : weight n ≤ n := Nat.digit_sum_le 2 n
  have s2 : weight (n - w) ≤ n - w := Nat.digit_sum_le 2 (n - w)
  unfold demand at h1 h2
  omega

private theorem sum_binary_powers (m : ℕ) :
    (∑ j ∈ range m, (2 : ℕ) ^ j) = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, pow_succ]
    have hp : 0 < (2 : ℕ) ^ m := by positivity
    omega

def endpoints (m : ℕ) : Finset ℕ :=
  insert (2 ^ (m + 1) - 1)
    ((range (m + 1)).image (fun j => 2 ^ (m + 1) - 1 - 2 ^ j))

theorem few_endpoints (m : ℕ) : (endpoints m).card ≤ m + 2 := by
  unfold endpoints
  have bound := card_image_le (s := range (m + 1))
    (f := fun j => 2 ^ (m + 1) - 1 - 2 ^ j)
  rw [card_range] at bound
  exact (card_insert_le _ _).trans (Nat.succ_le_succ bound)

theorem missing_bits {m extra n : ℕ} (hWeight : m ≤ weight n)
    (hn : n < 2 ^ (m + extra)) :
    ∃ holes : Finset ℕ, holes ⊆ range (m + extra) ∧ holes.card ≤ extra ∧
      n = 2 ^ (m + extra) - 1 - ∑ j ∈ holes, (2 : ℕ) ^ j := by
  let bits := n.bitIndices.toFinset
  let full := range (m + extra)
  let holes := full \ bits
  have sub : bits ⊆ full := by
    intro j hj
    apply mem_range.mpr
    by_contra! large
    have hbit := Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hj)
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) large
    exact (not_le_of_gt hn) (hpow.trans hbit)
  have hCard : holes.card ≤ extra := by
    unfold holes full
    rw [card_sdiff_of_subset sub, card_range]
    have hSize : bits.card = weight n := weight_card n
    omega
  have parts : (∑ j ∈ holes, (2 : ℕ) ^ j) + n = 2 ^ (m + extra) - 1 := by
    calc
      _ = (∑ j ∈ holes, (2 : ℕ) ^ j) + ∑ j ∈ bits, (2 : ℕ) ^ j := by
        rw [Finset.sum_toFinset_bitIndices_two_pow]
      _ = ∑ j ∈ full, (2 : ℕ) ^ j := sum_sdiff sub
      _ = _ := sum_binary_powers (m + extra)
  exact ⟨holes, sdiff_subset, hCard, by omega⟩

theorem high_weight_in_endpoints {m n : ℕ} (hWeight : m ≤ weight n)
    (hn : n < 2 ^ (m + 1)) : n ∈ endpoints m := by
  obtain ⟨holes, sub, hCard, eq⟩ := missing_bits hWeight hn
  by_cases live : holes.Nonempty
  · obtain ⟨j, hj⟩ := live
    have one : holes = {j} := by
      ext i
      constructor
      · intro hi
        exact mem_singleton.mpr (card_le_one.mp hCard i hi j hj)
      · intro hi
        rwa [mem_singleton.mp hi]
    rw [one, sum_singleton] at eq
    apply mem_insert_of_mem
    exact mem_image.mpr ⟨j, sub hj, eq.symm⟩
  · have empty : holes = ∅ := not_nonempty_iff_eq_empty.mp live
    exact mem_insert.mpr (Or.inl (by simpa [empty] using eq))

def deficitEndpoints (m extra : ℕ) : Finset ℕ :=
  ((range (extra+1)).biUnion (fun j => (range (m+extra)).powersetCard j)).image
    (fun holes => 2 ^ (m + extra) - 1 - ∑ j ∈ holes, (2 : ℕ) ^ j)

theorem deficit_endpoints_card (m extra : ℕ) :
    (deficitEndpoints m extra).card ≤ ∑ j ∈ range (extra+1), (m+extra).choose j := by
  unfold deficitEndpoints
  apply card_image_le.trans
  exact (card_biUnion_le (s := range (extra+1))
    (t := fun j => (range (m+extra)).powersetCard j)).trans_eq (by simp)

theorem deficit_endpoint {m extra n : ℕ} (hWeight : m ≤ weight n)
    (hn : n < 2 ^ (m + extra)) : n ∈ deficitEndpoints m extra := by
  obtain ⟨holes, sub, card, eq⟩ := missing_bits hWeight hn
  exact mem_image.mpr ⟨holes, mem_biUnion.mpr ⟨holes.card, mem_range.mpr (by omega),
    mem_powersetCard.mpr ⟨sub,rfl⟩⟩, eq.symm⟩

/-- Below the next binary power, all full divisibility endpoints lie in the finite shell. -/
theorem first_shell_candidate {n w : ℕ} (hDiv : n.descFactorial w ∣ n.centralBinom)
    (hn : n < 2 ^ (demand w + 1)) : n ∈ endpoints (demand w) :=
  high_weight_in_endpoints (binary_demand_le hDiv) hn

#print axioms Erdos396FirstShell.demand_eq_valuation
#print axioms Erdos396FirstShell.central_binomial_binary_valuation
#print axioms Erdos396FirstShell.binary_test
#print axioms Erdos396FirstShell.few_endpoints
#print axioms Erdos396FirstShell.first_shell_candidate
#print axioms Erdos396FirstShell.missing_bits
#print axioms Erdos396FirstShell.deficit_endpoints_card
#print axioms Erdos396FirstShell.deficit_endpoint

end Erdos396FirstShell
