import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic

/-! Finite low-digit carry budgets for four primes. -/

open Finset

namespace Erdos396SevenSeed

private theorem row_demand_le {p n r b i d : ℕ} (hp : p.Prime)
    (hNr : n % p^b = r) (hi : i < r) (hd : d+1 ≤ b)
    (hnodvd : ¬ p^(d+1) ∣ r-i) : (n-i).factorization p ≤ d := by
  have hrn : r ≤ n := hNr ▸ Nat.mod_le n (p^b)
  have hni : n-i ≠ 0 := (Nat.sub_pos_of_lt (hi.trans_le hrn)).ne'
  have hdecomp := Nat.mod_add_div n (p^b)
  rw [hNr] at hdecomp
  have heq : n-i = (r-i) + p^b*(n/(p^b)) := by omega
  by_contra! hb
  have hpdiv := (hp.pow_dvd_iff_le_factorization hni).mpr (by omega : d+1 ≤ (n-i).factorization p)
  have hterm : p^(d+1) ∣ p^b*(n/(p^b)) := (Nat.pow_dvd_pow p hd).trans (dvd_mul_right _ _)
  have hs : p^(d+1) ∣ ((r-i) + p^b*(n/(p^b))) - p^b*(n/(p^b)) :=
    Nat.dvd_sub (heq ▸ hpdiv) hterm
  rw [Nat.add_sub_cancel_right] at hs
  exact hnodvd hs

/-- A finite residue certificate gives a valuation inequality for every
integer with that residue, using just the supplied positions of carries. -/
theorem residue_supplies_carries {p n r b L : ℕ} (hp : p.Prime)
    (hNr : n % p^b = r) (hL : L ≤ r) (D : ℕ → ℕ) (J : Finset ℕ)
    (hrows : ∀ i ∈ range L, D i+1 ≤ b ∧ ¬ p^(D i+1) ∣ r-i)
    (hslots : ∀ j ∈ J, 0 < j ∧ j ≤ b ∧ p^j ≤ r % p^j + r % p^j)
    (hbudget : ∑ i ∈ range L, D i ≤ J.card) :
    (n.descFactorial L).factorization p ≤ n.centralBinom.factorization p := by
  have hrn : r ≤ n := hNr ▸ Nat.mod_le n (p^b)
  have hprod : (n.descFactorial L).factorization p = ∑ i ∈ range L, (n-i).factorization p := by
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod]
    · simp
    · intro i hi
      exact (Nat.sub_pos_of_lt ((mem_range.mp hi).trans_le (hL.trans hrn))).ne'
  have hJ : J.card ≤ n.centralBinom.factorization p := by
    let K := max (b+1) (Nat.log p (n+n)+1)
    have hlog : Nat.log p (n+n) < K :=
      (Nat.lt_succ_self _).trans_le (le_max_right _ _)
    have hbK : b < K := (Nat.lt_succ_self _).trans_le (le_max_left _ _)
    rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp hlog]
    apply card_le_card
    intro j hj
    obtain ⟨hj₀, hjb, hc⟩ := hslots j hj
    have hm : n % p^j = r % p^j := by
      rw [← hNr]
      exact (Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow p hjb)).symm
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hj₀, hjb.trans_lt hbK⟩, by rw [hm]; exact hc⟩
  rw [hprod]
  refine (sum_le_sum fun i hi ↦ ?_).trans (hbudget.trans hJ)
  obtain ⟨hd, hn⟩ := hrows i hi
  exact row_demand_le hp hNr ((mem_range.mp hi).trans_le hL) hd hn

theorem seed_2 {n : ℕ} (h : n % 16384 = 12382) :
    (n.descFactorial 7).factorization 2 ≤ n.centralBinom.factorization 2 := by
  refine residue_supplies_carries (p := 2) (b := 14) (r := 12382)
    (by norm_num) h (by decide)
    (fun i ↦ ([1, 0, 2, 0, 1, 0, 3] : List ℕ).getD i 0) {2, 3, 4, 5, 7, 13, 14} ?_ ?_ (by decide)
  · intro i hi
    have h7 := mem_range.mp hi
    interval_cases i <;> decide
  · intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem seed_3 {n : ℕ} (h : n % 94143178827 = 69744270897) :
    (n.descFactorial 7).factorization 3 ≤ n.centralBinom.factorization 3 := by
  refine residue_supplies_carries (p := 3) (b := 23) (r := 69744270897)
    (by norm_num) h (by decide)
    (fun i ↦ ([2, 0, 0, 1, 0, 0, 1] : List ℕ).getD i 0) {14, 15, 21, 23} ?_ ?_ (by decide)
  · intro i hi
    have h7 := mem_range.mp hi
    interval_cases i <;> decide
  · intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> decide

theorem seed_5 {n : ℕ} (h : n % 625 = 546) :
    (n.descFactorial 7).factorization 5 ≤ n.centralBinom.factorization 5 := by
  refine residue_supplies_carries (p := 5) (b := 4) (r := 546)
    (by norm_num) h (by decide)
    (fun i ↦ ([0, 1, 0, 0, 0, 0, 1] : List ℕ).getD i 0) {2, 4} ?_ ?_ (by decide)
  · intro i hi
    have h7 := mem_range.mp hi
    interval_cases i <;> decide
  · intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl <;> decide

theorem seed_7 {n : ℕ} (h : n % 117649 = 106141) :
    (n.descFactorial 7).factorization 7 ≤ n.centralBinom.factorization 7 := by
  refine residue_supplies_carries (p := 7) (b := 6) (r := 106141)
    (by norm_num) h (by decide)
    (fun i ↦ ([1, 0, 0, 0, 0, 0, 0] : List ℕ).getD i 0) {6} ?_ ?_ (by decide)
  · intro i hi
    have h7 := mem_range.mp hi
    interval_cases i <;> decide
  · intro j hj
    simp only [mem_singleton] at hj
    subst j
    decide

#print axioms residue_supplies_carries
#print axioms seed_2
#print axioms seed_3
#print axioms seed_5
#print axioms seed_7

end Erdos396SevenSeed
