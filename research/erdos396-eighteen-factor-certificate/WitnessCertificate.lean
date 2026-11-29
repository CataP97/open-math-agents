import FormalConjectures.ErdosProblems.«396»
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.NormNum.Prime

/-! A prime-power certificate for an explicit Erdős 396 witness. -/

namespace Erdos396Witness

open Finset

structure Entry where
  prime : ℕ
  exponent : ℕ
  cutoff : ℕ
  deriving DecidableEq

def Entry.power (entry : Entry) : ℕ := entry.prime ^ entry.exponent

def carryCount (p n cutoff : ℕ) : ℕ :=
  ((Ico 1 cutoff).filter (fun i => p^i ≤ n % p^i + n % p^i)).card

private lemma product_dvd {M : ℕ} (entries : List Entry)
    (distinct : (entries.map Entry.prime).Nodup)
    (prime : ∀ entry ∈ entries, entry.prime.Prime)
    (each : ∀ entry ∈ entries, entry.power ∣ M) :
    (entries.map Entry.power).prod ∣ M := by
  induction entries with
  | nil => simp
  | cons head tail ih =>
    rw [List.map_cons, List.prod_cons]
    obtain ⟨fresh, tailDistinct⟩ := List.nodup_cons.mp distinct
    have cp : head.power.Coprime (tail.map Entry.power).prod := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro q hq
      obtain ⟨entry, he, rfl⟩ := List.mem_map.mp hq
      have ne : head.prime ≠ entry.prime :=
        fun eq => fresh (List.mem_map.mpr ⟨entry, he, eq.symm⟩)
      exact (((Nat.coprime_primes (prime _ (by simp)) (prime _ (List.mem_cons_of_mem _ he))).mpr
        ne).pow_left head.exponent).pow_right entry.exponent
    exact cp.mul_dvd_of_dvd_of_dvd (each _ (by simp)) (ih tailDistinct
      (fun entry he => prime entry (List.mem_cons_of_mem _ he))
      (fun entry he => each entry (List.mem_cons_of_mem _ he)))

/-- Kummer's carry test for a single prime power. -/
theorem power_dvd_central_iff {n p e cutoff : ℕ} (positive : 0 < n) (prime : p.Prime)
    (upper : n+n < p^cutoff) : p^e ∣ n.centralBinom ↔ e ≤ carryCount p n cutoff := by
  have nonzero : cutoff ≠ 0 := by
    intro h
    rw [h, pow_zero] at upper
    omega
  have log := (Nat.log_lt_iff_lt_pow prime.one_lt (by omega : n+n ≠ 0)).mpr upper
  have factor : n.centralBinom.factorization p = carryCount p n cutoff := by
    simpa only [Nat.centralBinom_eq_two_mul_choose, two_mul, carryCount] using
      Nat.factorization_choose' (n := n) (k := n) prime log
  rw [prime.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n), factor]

/-- The window product can be checked by its factored value and a carry
certificate for each distinct prime factor. -/
theorem verify {n k : ℕ} (positive : 0 < n) (entries : List Entry)
    (window : (entries.map Entry.power).prod = n.descFactorial (k+1))
    (distinct : (entries.map Entry.prime).Nodup)
    (valid : ∀ entry ∈ entries, entry.prime.Prime ∧
      n+n < entry.prime^entry.cutoff ∧ entry.exponent ≤ carryCount entry.prime n entry.cutoff) :
    n.descFactorial (k+1) ∣ n.centralBinom := by
  rw [← window]
  apply product_dvd entries distinct (fun p hp => (valid p hp).1)
  intro entry he
  obtain ⟨prime, upper, enough⟩ := valid entry he
  exact (power_dvd_central_iff positive prime upper).mpr enough

/-- Witnesses in the original statement always have a positive window. -/
theorem index_lt_endpoint {n k : ℕ}
    (h : n.descFactorial (k+1) ∣ n.centralBinom) : k < n := by
  by_contra! hle
  have zero := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n < k+1)
  rw [zero] at h
  exact Nat.centralBinom_ne_zero n (by simpa using h)

end Erdos396Witness

#print axioms Erdos396Witness.verify
#print axioms Erdos396Witness.power_dvd_central_iff
#print axioms Erdos396Witness.index_lt_endpoint
