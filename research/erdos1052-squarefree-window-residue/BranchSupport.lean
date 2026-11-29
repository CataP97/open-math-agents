import SquarefreeIndices
import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! Account for the full binary contribution of the mandatory simple primes. -/

namespace Erdos1052WindowResidue

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

def mandatorySimplePrimes : Finset ℕ := {3,5,7,19,31,223,607,3967,7933}

def mandatoryOddPrimes : Finset ℕ := insert 65537 mandatorySimplePrimes

private theorem simple_arithmetic :
    ∀ p∈mandatorySimplePrimes, p.Prime ∧ p ≠ 2 ∧ p < 25000 ∧ ¬ (2:ℕ)^11 ∣ p-1 := by
  intro p hp
  simp only [mandatorySimplePrimes, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by norm_num, by decide, by decide, by decide +kernel⟩

private theorem mandatory_arithmetic (prime65537 : Nat.Prime 65537) :
    ∀ p∈mandatoryOddPrimes, p.Prime ∧ p ≠ 2 ∧ (p=65537 ∨ ¬ (2:ℕ)^11 ∣ p-1) := by
  intro p hp
  rcases mem_insert.mp hp with rfl | hs
  · exact ⟨prime65537, by decide, Or.inl rfl⟩
  · obtain ⟨prime, odd, _, ndvd⟩ := simple_arithmetic p hs
    exact ⟨prime, odd, Or.inr ndvd⟩

theorem mandatory_odd_divisors {n : ℕ} {S : Finset ℕ}
    (repeated : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (large : 65537∈S)
    (d3 : 3∣n) (d5 : 5∣n) (d7 : 7∣n) (d19 : 19∣n) (d31 : 31∣n)
    (d223 : 223∣n) (d607 : 607∣n) (d3967 : 3967∣n) (d7933 : 7933∣n) :
    ∀ p∈mandatoryOddPrimes, p∣n := by
  intro p hp
  simp only [mandatoryOddPrimes, mandatorySimplePrimes, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (dvd_pow_self 65537 (by decide : 2 ≠ 0)).trans ((repeated 65537).mp large).2.2
  · exact d3
  · exact d5
  · exact d7
  · exact d19
  · exact d31
  · exact d223
  · exact d607
  · exact d3967
  · exact d7933

private theorem odd_component_even {n p : ℕ} (prime : p.Prime) (odd : p ≠ 2) :
    2 ∣ 1+p^n.factorization p := by
  rw [Nat.add_comm, ← even_iff_two_dvd]
  exact (prime.odd_of_ne_two odd).pow.add_one

private theorem mandatory_binary_supply {n : ℕ} {S : Finset ℕ} (n0 : n ≠ 0)
    (known : ∀ p∈mandatoryOddPrimes, p∣n)
    (repeated : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (large : ∀ p∈S, 25000 ≤ p) (prime65537 : Nat.Prime 65537) :
    2^32 ∣ ∏ p∈mandatoryOddPrimes, (1+p^n.factorization p) := by
  have simple (p : ℕ) (hp : p∈mandatorySimplePrimes) : n.factorization p = 1 := by
    obtain ⟨prime, odd, small, _⟩ := simple_arithmetic p hp
    have dvd := known p (mem_insert_of_mem hp)
    have positive := prime.factorization_pos_of_dvd n0 dvd
    have cap : ¬ 2 ≤ n.factorization p := by
      intro two
      have square := (prime.pow_dvd_iff_le_factorization n0).mpr two
      exact (Nat.not_le_of_lt small) (large p ((repeated p).mpr ⟨prime, odd, square⟩))
    omega
  have fixed : 2^31 ∣ ∏ p∈mandatorySimplePrimes, (1+p^n.factorization p) := by
    rw [show (∏ p∈mandatorySimplePrimes, (1+p^n.factorization p)) =
        ∏ p∈mandatorySimplePrimes, (1+p) from
      Finset.prod_congr rfl (fun p hp => by rw [simple p hp, pow_one])]
    decide +kernel
  rw [mandatoryOddPrimes, Finset.prod_insert (by decide : 65537∉mandatorySimplePrimes)]
  change (2:ℕ)*2^31 ∣ _
  exact mul_dvd_mul (odd_component_even prime65537 (by decide)) fixed

theorem unitary_window_count_budget {n D k : ℕ} {S : Finset ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n) (depth : 10 ≤ k)
    (factor : D∣n) (known : ∀ p∈mandatoryOddPrimes, p∣n)
    (repeated : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (large : ∀ p∈S, 25000 ≤ p) (inS : 65537∈S)
    (window : ∀ p, p.Prime → p∣D → p∉S ∧ 2^(k+1)∣p-1) :
    D.primeFactors.card + 30 + S.card ≤ padicValNat 2 n := by
  let component (p : ℕ) := 1+p^n.factorization p
  let extra := S.erase 65537
  let counted := D.primeFactors ∪ extra
  have n0 := perfect.2.ne'
  have prime65537 := ((repeated 65537).mp inS).1
  have power : (2:ℕ)^11 ∣ 2^(k+1) := pow_dvd_pow 2 (by omega)
  have odd (p : ℕ) (hp : p∈D.primeFactors) : p ≠ 2 := by
    have d := Nat.dvd_of_mem_primeFactors hp
    rintro rfl
    exact (by decide : ¬ (2:ℕ)^11 ∣ 2-1) (power.trans (window 2 Nat.prime_two d).2)
  have both : D.primeFactors ⊆ n.primeFactors := by
    intro p hp
    have prime := Nat.prime_of_mem_primeFactors hp
    have d := Nat.dvd_of_mem_primeFactors hp
    exact Nat.mem_primeFactors.mpr ⟨prime, d.trans factor, n0⟩
  have forced : mandatoryOddPrimes ⊆ n.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(mandatory_arithmetic prime65537 p hp).1, known p hp, n0⟩
  have separate : Disjoint D.primeFactors mandatoryOddPrimes := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have here := window p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    rcases (mandatory_arithmetic prime65537 p hq).2.2 with rfl | forbids
    · exact here.1 inS
    · exact forbids (power.trans here.2)
  have extraFacts (p : ℕ) (hp : p∈extra) : p.Prime ∧ p≠2 ∧ p^2∣n :=
    (repeated p).mp (mem_of_mem_erase hp)
  have extraSub : extra ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨prime, _, dvd⟩ := extraFacts p hp
    exact Nat.mem_primeFactors.mpr
      ⟨prime, (dvd_pow_self p (by decide : 2 ≠ 0)).trans dvd, n0⟩
  have extraOutside : Disjoint extra mandatoryOddPrimes := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    rcases mem_insert.mp hq with rfl | hsmall
    · exact (ne_of_mem_erase hp) rfl
    · exact (not_lt_of_ge (large p (mem_of_mem_erase hp))) (simple_arithmetic p hsmall).2.2.1
  have extraAway : Disjoint D.primeFactors extra := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (window p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)).1
      (mem_of_mem_erase hq)
  have allSeparate : Disjoint counted mandatoryOddPrimes := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    rcases mem_union.mp hp with a | b
    · exact Finset.disjoint_left.mp separate a hq
    · exact Finset.disjoint_left.mp extraOutside b hq
  have direct : 2^counted.card ∣ ∏ p∈counted, component p := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd _ _
    intro p hp
    rcases mem_union.mp hp with a | b
    · exact odd_component_even (Nat.prime_of_mem_primeFactors a) (odd p a)
    · obtain ⟨prime, nd, _⟩ := extraFacts p b
      exact odd_component_even prime nd
  have covered := union_subset (union_subset both extraSub) forced
  have combined : 2^(counted.card+32) ∣
      (∏ p∈counted, component p)*(∏ p∈mandatoryOddPrimes, component p) := by
    rw [pow_add]
    exact mul_dvd_mul direct (mandatory_binary_supply n0 known repeated large prime65537)
  rw [← Finset.prod_union allSeparate] at combined
  have all := combined.trans (Finset.prod_dvd_prod_of_subset _ _ component covered)
  change 2^(counted.card+32) ∣ ∏ p∈n.primeFactors, (1+p^n.factorization p) at all
  rw [prod_eq_two_mul perfect] at all
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have val := (padicValNat_dvd_iff_le (Nat.mul_ne_zero (by decide : (2:ℕ) ≠ 0) n0)).mp all
  rw [padicValNat.mul (by decide) n0, padicValNat_self] at val
  have parts : counted.card = D.primeFactors.card + extra.card :=
    Finset.card_union_of_disjoint extraAway
  have size : extra.card + 1 = S.card := Finset.card_erase_add_one inS
  omega

theorem large_prime_in_registered_window {n D k : ℕ} {S : Finset ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n) (depth : 10 ≤ k)
    (factor : D∣n) (sf : Squarefree D) (known : ∀ p∈mandatoryOddPrimes, p∣n)
    (repeated : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (large : ∀ p∈S, 25000 ≤ p)
    (inS : 65537∈S) (residue : D % 2^(k+16) = 1+2^(k+15))
    (window : ∀ p, p.Prime → p∣D → p∉S ∧ 2^(k+1)∣p-1) :
    ∃ p, p.Prime ∧ p∣D ∧
      2^(k+1+min (k+1) 14) ≤ (padicValNat 2 n-(30+S.card))*(p-1) := by
  have cap := unitary_window_count_budget perfect depth factor known repeated large inS window
  exact exists_large_window_prime sf (show 7 ≤ k by omega)
    (fun p hp => (window p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)).2)
    residue (by omega)

end Erdos1052WindowResidue

#print axioms Erdos1052WindowResidue.mandatory_odd_divisors
#print axioms Erdos1052WindowResidue.unitary_window_count_budget
#print axioms Erdos1052WindowResidue.large_prime_in_registered_window
