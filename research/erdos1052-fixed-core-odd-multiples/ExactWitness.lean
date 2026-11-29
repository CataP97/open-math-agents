import ExponentWindow

/-!
Connection to the original fixed-core step. The factorization of the unitary sum
is from scott-cmd11's merged parity reduction, PR #51286.
-/

namespace Erdos1052ExponentAntichain

open Finset

lemma u_eq_seed_mul_sigma {c a : ℕ} (hc : Odd c) (ha : a ≠ 0) :
    let b := 2 ^ a * c
    (∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)) =
      (2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have h2a0 : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero a (by decide)
  have h2ndvd : ¬ 2 ∣ c := by intro h; obtain ⟨k, hk⟩ := hc; omega
  have h2nmem : 2 ∉ c.primeFactors := fun h => h2ndvd (Nat.dvd_of_mem_primeFactors h)
  have hcfac2 : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2ndvd
  let b := 2 ^ a * c
  have hb_pf : b.primeFactors = insert 2 c.primeFactors := by
    dsimp only [b]
    rw [Nat.primeFactors_mul h2a0 hc0, Nat.primeFactors_pow 2 ha,
      Nat.Prime.primeFactors Nat.prime_two, Finset.singleton_union]
  have hb_fac2 : b.factorization 2 = a := by
    dsimp only [b]
    rw [Nat.factorization_mul h2a0 hc0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, hcfac2, add_zero]
  have hb_fac_odd : ∀ q ∈ c.primeFactors, b.factorization q = c.factorization q := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := fun h => h2nmem (h ▸ hq)
    have hqndvd : ¬ q ∣ 2 ^ a := by
      intro hd
      rcases (Nat.dvd_prime Nat.prime_two).mp (hqp.dvd_of_dvd_pow hd) with h1 | h2
      · exact hqp.ne_one h1
      · exact hq2 h2
    dsimp only [b]
    rw [Nat.factorization_mul h2a0 hc0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hqndvd, zero_add]
  dsimp only
  change (∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)) = _
  rw [hb_pf, Finset.prod_insert h2nmem, hb_fac2, add_comm 1 (2 ^ a)]
  congr 1
  exact Finset.prod_congr rfl (fun q hq => by rw [hb_fac_odd q hq])

def coreSum (c : ℕ) : ℕ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)

def Witness (c a : ℕ) (S : Finset ℕ) : Prop :=
  let b := 2 ^ a * c
  let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
  5 ≤ a ∧ 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p

theorem witness_balance {c a : ℕ} {S : Finset ℕ} (hc : Odd c) (h : Witness c a S) :
    5 ≤ a ∧ OddSupport c S ∧ Balance c (coreSum c) a S := by
  obtain ⟨ha, _, _, hS, he⟩ := h
  have h2 : 2 ∣ 2 ^ a * c := by
    apply dvd_mul_of_dvd_left
    rw [show a = (a - 1) + 1 by omega, pow_succ]
    exact dvd_mul_left _ _
  refine ⟨ha, fun p hp => ?_, ?_⟩
  · obtain ⟨hp', hpd⟩ := hS p hp
    exact ⟨hp', fun h => hpd (h ▸ h2), fun h => hpd (dvd_mul_of_dvd_right h _)⟩
  · have hU := u_eq_seed_mul_sigma hc (show a ≠ 0 by omega)
    rw [hU] at he
    simpa [Balance, coreSum, Nat.add_comm] using he

theorem witness_odd_multiple_forces_chain {c a b : ℕ} {S T : Finset ℕ}
    (hc : Odd c) (hA : Witness c a S) (hB : Witness c b T)
    (hgt : a < b) (hMul : ∃ k : ℕ, Odd k ∧ b = a * k) :
    S ⊆ T ∧ Even a ∧ (a + 1).Prime ∧
      2 ^ (a + 1) - 1 ∈ T \ S ∧ 2 ^ (a + 2) - 3 ∈ T \ S ∧
      (2 ^ (a + 3) - 1 ∉ T \ S → 2 ^ (a + 3) - 7 ∈ T \ S) := by
  have hc0 : 0 < c := by obtain ⟨j, hj⟩ := hc; omega
  obtain ⟨ha, hS, heA⟩ := witness_balance hc hA
  obtain ⟨_, hT, heB⟩ := witness_balance hc hB
  exact odd_multiple_forces_chain hc0 ha hgt hS hT heA heB hMul

theorem witness_no_proper_odd_multiple_through_126 {c a b : ℕ} {S T : Finset ℕ}
    (hc : Odd c) (hA : Witness c a S) (hB : Witness c b T)
    (h126 : a ≤ 126) (hgt : a < b) (hMul : ∃ k : ℕ, Odd k ∧ b = a * k) : False := by
  have hc0 : 0 < c := by obtain ⟨j, hj⟩ := hc; omega
  obtain ⟨ha, hS, heA⟩ := witness_balance hc hA
  obtain ⟨_, hT, heB⟩ := witness_balance hc hB
  exact no_proper_odd_multiple_through_126 hc0 ha h126 hgt hS hT heA heB hMul

def wallSupport : Finset ℕ := {3, 7, 11, 13, 19, 37, 79, 109, 157, 313}

theorem wall_support : OddSupport 625 wallSupport := by
  unfold OddSupport
  decide +kernel

theorem wall_balance : Balance 625 626 18 wallSupport := by
  unfold Balance
  decide +kernel

theorem wall_odd_multiples_infeasible {b : ℕ} {T : Finset ℕ}
    (hB : Witness 625 b T) (hgt : 18 < b) (hMul : ∃ k : ℕ, Odd k ∧ b = 18 * k) :
    False := by
  obtain ⟨_, hT, heB⟩ := witness_balance (by decide) hB
  have hC : coreSum 625 = 626 := by decide +kernel
  rw [hC] at heB
  exact no_proper_odd_multiple_through_126 (c := 625) (C := 626) (a := 18)
    (by decide) (by decide) (by decide) hgt wall_support hT wall_balance heB hMul

#print axioms Erdos1052ExponentAntichain.witness_balance
#print axioms Erdos1052ExponentAntichain.witness_odd_multiple_forces_chain
#print axioms Erdos1052ExponentAntichain.witness_no_proper_odd_multiple_through_126
#print axioms Erdos1052ExponentAntichain.wall_support
#print axioms Erdos1052ExponentAntichain.wall_balance
#print axioms Erdos1052ExponentAntichain.wall_odd_multiples_infeasible

end Erdos1052ExponentAntichain
