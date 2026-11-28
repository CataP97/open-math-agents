import ManySeedSupport

/-! Valuation budgets for a component supplying several seed primes. -/

namespace Erdos1052ManySeedSupport

open Finset

/-- The support budget can be written in terms of the increase in
valuation supplied by one component, summed over its seed primes. -/
theorem component_seed_valuation_budget {n q c k : ℕ} {S U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hEven : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 0)
    (hq : q ∈ n.primeFactors) (hk : Odd k) (he : n.factorization q = c * k)
    (hBase : q^c % 3 = 1)
    (hU : ∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ p % 3 = 2 ∧ p ∣ q^c + 1) :
    (∑ p ∈ U, (1 + (padicValNat p (1 + q^n.factorization q) -
        padicValNat p (1 + q^c)))) + (if q ∈ S then 1 else 0) ≤ S.card := by
  have hCount := component_many_seed_support h hS hEven hq hk he hBase hU
  have hVal (p : ℕ) (hp : p ∈ U) :
      padicValNat p (1 + q^n.factorization q) - padicValNat p (1 + q^c) = padicValNat p k := by
    obtain ⟨hpPrime, hp2, _, hpDvd⟩ := hU p hp
    rw [he, component_lifted_valuation hpPrime hp2 hk hpDvd, Nat.add_sub_cancel_left]
  have hSum :
      (∑ p ∈ U, (1 + (padicValNat p (1 + q^n.factorization q) - padicValNat p (1 + q^c)))) =
        U.card + (∑ p ∈ U, padicValNat p k) := by
    calc
      _ = ∑ p ∈ U, (1 + padicValNat p k) := sum_congr rfl (fun p hp => by rw [hVal p hp])
      _ = _ := by rw [sum_add_distrib, ← card_eq_sum_ones]
  rwa [hSum]

/-- If the repeated component at 13 has exponent twice an odd number,
its contributions to 5 and 17 jointly consume places in the support. -/
theorem supplier_thirteen_valuation_budget {n k : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hEven : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 0)
    (h13 : 13 ∈ S) (hk : Odd k) (he : n.factorization 13 = 2 * k) :
    padicValNat 5 (1 + 13^n.factorization 13) +
      padicValNat 17 (1 + 13^n.factorization 13) + 1 ≤ S.card := by
  obtain ⟨hPrime, _, hDiv⟩ := (hS 13).mp h13
  have hPF : 13 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hPrime, (dvd_pow_self 13 (by decide)).trans hDiv, h.2.ne'⟩
  have hSeeds (p : ℕ) (hp : p ∈ ({5, 17} : Finset ℕ)) :
      p.Prime ∧ p ≠ 2 ∧ p % 3 = 2 ∧ p ∣ 13^2 + 1 := by
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  have hCount := component_many_seed_support h hS hEven hPF hk he (by decide) hSeeds
  have hVal5 := component_lifted_valuation (q := 13) (c := 2) (p := 5)
    (by decide) (by decide) hk (by decide)
  have hVal17 := component_lifted_valuation (q := 13) (c := 2) (p := 17)
    (by decide) (by decide) hk (by decide)
  have hInit5 : padicValNat 5 (1 + 13^2) = 1 := by decide +kernel
  have hInit17 : padicValNat 17 (1 + 13^2) = 1 := by decide +kernel
  rw [hInit5] at hVal5
  rw [hInit17] at hVal17
  rw [he, hVal5, hVal17]
  have hSum :
      ∑ p ∈ ({5, 17} : Finset ℕ), padicValNat p k = padicValNat 5 k + padicValNat 17 k := by
    rw [sum_pair (by decide : (5 : ℕ) ≠ 17)]
  rw [hSum, if_pos h13] at hCount
  have hCard : ({5, 17} : Finset ℕ).card = 2 := by decide
  rw [hCard] at hCount
  omega

#print axioms component_seed_valuation_budget
#print axioms supplier_thirteen_valuation_budget

end Erdos1052ManySeedSupport
