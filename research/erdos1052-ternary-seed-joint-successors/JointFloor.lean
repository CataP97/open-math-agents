import CombinedMatching
import TernaryCofactor

/-! The weighted binary budget for the two seed families. -/

namespace Erdos1052Ternary764

open Finset Erdos1052Binary764

theorem odd_support_with_seven {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (only : RepeatedThree n) (e3 : n.factorization 3=764) :
    (n.primeFactors.filter (fun p => p ≠ 2)).card+2 ≤ n.factorization 2+1 := by
  let O := n.primeFactors.filter (fun p => p ≠ 2)
  let value (p : ℕ) := (1+p^n.factorization p).factorization 2
  have bigSeven := mem_of_supply hn (by decide : Nat.Prime 7) (by decide) (root_7 hn only e3)
  have seven : 7 ∈ O := Finset.mem_filter.mpr ⟨bigSeven,by decide⟩
  have v7 : value 7=3 := by
    unfold value
    rw [simple_exp hn only bigSeven (by decide),pow_one]
    decide +kernel
  have odd_value (p : ℕ) (hp : p ∈ O) : 1 ≤ value p := by
    obtain ⟨mp,notTwo⟩ := Finset.mem_filter.mp hp
    have odd := (Nat.prime_of_mem_primeFactors mp).odd_of_ne_two notTwo
    have d : 2 ∣ 1+p^n.factorization p := by
      rw [add_comm,← even_iff_two_dvd]
      exact (odd.pow).add_one
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp d
  have total : ∑ p ∈ n.primeFactors, value p = n.factorization 2+1 := by
    unfold value
    rw [← Nat.factorization_prod_apply (g:=fun p => 1+p^n.factorization p) (fun _ _ => by omega),
      OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
      Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne',Finsupp.add_apply,Nat.prime_two.factorization_self]
    omega
  have cap : (∑ p ∈ O, value p) ≤ n.factorization 2+1 := by
    rw [← total]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have tail : (O.erase 7).card ≤ ∑ p ∈ O.erase 7, value p := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun p hp => odd_value p (Finset.mem_of_mem_erase hp)
  rw [← Finset.sum_erase_add _ _ seven,v7] at cap
  have card : (O.erase 7).card+1=O.card := by
    rw [Finset.card_erase_of_mem seven]
    have := Finset.card_pos.mpr ⟨7,seven⟩
    omega
  change O.card+2 ≤ _
  omega

theorem eight_extra_binary_units {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (only : RepeatedThree n)
    (e3 : n.factorization 3=764) (pos : 0 < n.factorization 2)
    (even : Even (n.factorization 2))
    (binary : ∀ q ∈ binaryRoots n, ∃ r : ℕ, r.Prime ∧ 3<r ∧ r ∣ q+1) :
    2*(binaryRoots n).card+8 ≤ n.factorization 2 := by
  have lower := odd_support_of_joint_successors hn only e3 pos even binary
  have upper := odd_support_with_seven hn only e3
  have ternary := ternary_roots_at_least_three hn only e3
  omega

theorem no_binary_exponent_eight {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (only : RepeatedThree n) (e3 : n.factorization 3=764)
    (binary : ∀ q ∈ binaryRoots n, ∃ r : ℕ, r.Prime ∧ 3<r ∧ r ∣ q+1)
    (e2 : n.factorization 2=8) : False := by
  have even : Even (n.factorization 2) := by rw [e2]; decide
  have budget := eight_extra_binary_units hn only e3 (by omega) even binary
  have root : 257 ∈ binaryRoots n := by
    unfold binaryRoots
    rw [e2]
    decide +kernel
  have count := Finset.card_pos.mpr ⟨257,root⟩
  omega

end Erdos1052Ternary764

#print axioms Erdos1052Ternary764.odd_support_with_seven
#print axioms Erdos1052Ternary764.eight_extra_binary_units
#print axioms Erdos1052Ternary764.no_binary_exponent_eight
