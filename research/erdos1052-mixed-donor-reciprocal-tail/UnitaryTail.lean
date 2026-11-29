import ReciprocalTail
import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1

/-! Application to every nonterminal simple prime of a unitary perfect number. -/

namespace Erdos1052ReciprocalTail

open Finset
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1
  (disjoint_simple_children simple_reciprocal_sum_lt_one two_mul_child_mul_core_dvd_shift)

def simpleOdd (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)

noncomputable def nonterminal (n : ℕ) : Finset ℕ := by
  classical
  exact (simpleOdd n).filter (fun p => ∃ r ∈ simpleOdd n, r∣p+1)

noncomputable def mixedDonors (n : ℕ) : Finset ℕ := by
  classical
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  exact (nonterminal n).filter (fun p => ∃ q ∈ R, q∣p+1)

theorem uniform_unitary_nonterminal_tail
    (sieve : ∀ m : ℕ, 2 ≤ m → Summable (primePairWeight m)) {ε : ℝ} (hε : 0<ε) :
    ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∑ p∈(nonterminal n).filter (fun p => B ≤ p), (1:ℝ)/p) < ε := by
  classical
  obtain ⟨B,hB⟩ := uniform_reciprocal_tail sieve hε
  refine ⟨B,?_⟩
  intro n hn
  let S := simpleOdd n
  let T := nonterminal n
  have hhas (p : ℕ) (hp : p∈T) : ∃ r∈S, r∣p+1 := (mem_filter.mp hp).2
  let c (p : ℕ) := if hp : p∈T then (hhas p hp).choose else 0
  have hchild (p : ℕ) (hp : p∈T) : c p∈S ∧ c p∣p+1 := by
    simpa only [c, dif_pos hp] using (hhas p hp).choose_spec
  have hprime (p : ℕ) (hp : p∈S) : p.Prime :=
    Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have hparent (p : ℕ) (hp : p∈T) : p∈S := (mem_filter.mp hp).1
  have hvalid (p : ℕ) (hp : p∈T) :
      p.Prime ∧ c p∈S ∧ c p∣p+1 ∧ 2*c p ≤ p+1 := by
    obtain ⟨hmem,hdiv⟩ := hchild p hp
    have hw := two_mul_child_mul_core_dvd_shift (hparent p hp) hmem hdiv
    have htwo : 2*c p∣p+1 := (dvd_mul_right _ _).trans hw
    exact ⟨hprime p (hparent p hp),hmem,hdiv,Nat.le_of_dvd (Nat.succ_pos _) htwo⟩
  have hInj : Set.InjOn c T := by
    intro p hp q hq h
    obtain ⟨hmem,hdiv⟩ := hchild p hp
    exact disjoint_simple_children hn (hparent p hp) (hparent q hq)
      hmem hdiv (h.symm ▸ (hchild q hq).2)
  have hq : (∑ p∈S, (1:ℚ)/p) < 1 := by
    simpa only [S, simpleOdd, one_div] using simple_reciprocal_sum_lt_one hn
  have hreal : (∑ p∈S, (1:ℝ)/p) < 1 := by
    simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using
      (Rat.cast_lt (K:=ℝ)).mpr hq
  exact hB S T c hprime hvalid hInj hreal.le

theorem uniform_unitary_mixed_donor_tail
    (sieve : ∀ m : ℕ, 2 ≤ m → Summable (primePairWeight m)) {ε : ℝ} (hε : 0<ε) :
    ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∑ p∈(mixedDonors n).filter (fun p => B ≤ p), (1:ℝ)/p) < ε := by
  classical
  obtain ⟨B,hB⟩ := uniform_unitary_nonterminal_tail sieve hε
  refine ⟨B,?_⟩
  intro n hn
  apply lt_of_le_of_lt _ (hB n hn)
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hm,hpB⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp hm).1,hpB⟩
  · intro p _ _
    positivity

theorem uniform_unitary_mixed_abundance_tail
    (sieve : ∀ m : ℕ, 2 ≤ m → Summable (primePairWeight m)) {ε : ℝ} (hε : 0<ε) :
    ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∏ p∈(mixedDonors n).filter (fun p => B ≤ p), (1+(1:ℝ)/p)) < Real.exp ε := by
  classical
  obtain ⟨B,hB⟩ := uniform_unitary_mixed_donor_tail sieve hε
  exact ⟨B,fun n hn => (Real.prod_one_add_le_exp_sum _ (fun _ => by positivity)).trans_lt
    (Real.exp_lt_exp.mpr (hB n hn))⟩

#print axioms uniform_unitary_nonterminal_tail
#print axioms uniform_unitary_mixed_donor_tail
#print axioms uniform_unitary_mixed_abundance_tail

end Erdos1052ReciprocalTail
