import DepthCuts

/-! Instantiate the two generations of support in the registered thin branch. -/

namespace Erdos1052WindowSupport

open Finset Erdos1052WindowResidue

def depthMinimum (k : ℕ) : ℕ :=
  match k with
  | 10 => 79873
  | 11 | 12 | 13 => 638977
  | 14 | 15 | 16 => 2752513
  | 17 => 16515073
  | 18 => 28311553
  | _ => 27893

private theorem supported_exponent_one {n p : ℕ} {S : Finset ℕ} (n0 : n≠0)
    (repeated : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (prime : p.Prime) (odd : p≠2) (inN : p∣n) (notRepeated : p∉S) :
    n.factorization p=1 := by
  have positive := prime.factorization_pos_of_dvd n0 inN
  have capped : ¬ 2≤n.factorization p := fun e =>
    notRepeated ((repeated p).mpr ⟨prime,odd,(prime.pow_dvd_iff_le_factorization n0).mpr e⟩)
  omega

theorem thin_branch_window_support {n D k : ℕ} {S : Finset ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n) (depth : 10 ≤ k)
    (repeated : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (large : ∀ p∈S, 25000 ≤ p)
    (seed : 65537∈S) (k_eq : k=padicValNat 2 (n.factorization 65537))
    (sf : Squarefree D) (factor : D∣n) (lowLayer : D∣65537^(2^k)+1)
    (small : ∀ p∈mandatorySimplePrimes, p∣n)
    (window : ∀ p, p.Prime → p∣D → p∉S ∧ 2^(k+1)∣p-1) :
    ((usedProduct*D)*halfSuccessorProduct D ∣ n) ∧
      Nat.Coprime (usedProduct*D) (halfSuccessorProduct D) ∧
      (∀ p∈D.primeFactors, depthMinimum k ≤ p) := by
  have n0 := perfect.2.ne'
  have mandatoryFacts : ∀ p∈mandatorySimplePrimes, p.Prime ∧ p≠2 ∧ p<25000 := by
    intro p hp
    simp only [mandatorySimplePrimes,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by decide, by decide⟩
  have known : mandatorySimplePrimes ⊆ n.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(mandatoryFacts p hp).1,small p hp,n0⟩
  have simple : ∀ p∈mandatorySimplePrimes, n.factorization p=1 := by
    intro p hp
    obtain ⟨prime,odd,smallp⟩ := mandatoryFacts p hp
    exact supported_exponent_one n0 repeated prime odd (small p hp)
      (fun ps => (not_le_of_gt smallp) (large p ps))
  have wFacts : ∀ p∈D.primeFactors, n.factorization p=1 ∧ 2^(k+1)∣p-1 := by
    intro p hp
    have prime := Nat.prime_of_mem_primeFactors hp
    have pd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨notRepeated,progress⟩ := window p prime pd
    have odd : p≠2 := by
      rintro rfl
      exact (by decide : ¬ (2:ℕ)∣2-1) ((dvd_pow_self 2 (by omega : k+1≠0)).trans progress)
    exact ⟨supported_exponent_one n0 repeated prime odd (pd.trans factor) notRepeated,progress⟩
  have seedFacts := (repeated 65537).mp seed
  have seedDvd : 65537∣n := (dvd_pow_self 65537 (by decide : 2≠0)).trans seedFacts.2.2
  have seedMem := Nat.mem_primeFactors.mpr ⟨seedFacts.1,seedDvd,n0⟩
  have seedRepeat := (seedFacts.1.pow_dvd_iff_le_factorization n0).mp seedFacts.2.2
  have combined := window_and_successors_divide perfect depth sf factor lowLayer k_eq
    seedMem seedRepeat known simple wFacts
  have coprime := successor_disjoint_support n0 combined simple (fun p hp => (wFacts p hp).1)
  have repeatedLarge (q : ℕ) (hq : q∈n.primeFactors) (odd : q≠2) (twice : 2≤n.factorization q) :
      25000≤q := by
    have prime := Nat.prime_of_mem_primeFactors hq
    exact large q ((repeated q).mpr ⟨prime,odd,(prime.pow_dvd_iff_le_factorization n0).mpr twice⟩)
  refine ⟨combined,coprime,?_⟩
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  have power := (wFacts p hp).2
  have notSmall := forbidden_for_window perfect known simple repeatedLarge combined coprime hp
  by_cases hi : k≤18
  · interval_cases k
    · exact depth10_prime_lower prime power notSmall
    · exact depth11_prime_lower prime power notSmall
    · exact depth12_prime_lower prime power notSmall
    · exact depth13_prime_lower prime power notSmall
    · exact depth14_prime_lower prime power notSmall
    · exact depth15_prime_lower prime power notSmall
    · exact depth16_prime_lower prime power notSmall
    · exact depth17_prime_lower prime power notSmall
    · exact depth18_prime_lower prime power notSmall
  · have equality : depthMinimum k = 27893 := by
      unfold depthMinimum
      split <;> omega
    rw [equality]
    exact generation_window_prime_lower perfect known simple repeatedLarge combined coprime hp
      ((pow_dvd_pow 2 (by omega : 11≤k+1)).trans power)

end Erdos1052WindowSupport

#print axioms Erdos1052WindowSupport.thin_branch_window_support
