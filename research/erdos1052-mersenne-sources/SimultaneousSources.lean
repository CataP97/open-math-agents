import ExponentReduction
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Dirichlet's theorem realizes simultaneous single-copy local supplies. -/

namespace Erdos1052MersenneSources

open Finset

private theorem single_copy_iff {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) :
    a.factorization p = 1 ↔ p ∣ a ∧ ¬p^2 ∣ a := by
  rw [hp.dvd_iff_one_le_factorization ha, hp.pow_dvd_iff_le_factorization ha]
  omega

/-- If R is odd and squarefree, with residue zero or one modulo three,
there are arbitrarily large prime sources supplying each factor of R and
the prime two exactly once. The residue of the source is prescribed. -/
theorem many_prime_sources {R : ℕ} (hOdd : Odd R) (hSquarefree : Squarefree R)
    (hResidue : R % 3 ≠ 2) (B : ℕ) :
    ∃ q > B, q.Prime ∧ q % 3 = (2*R-1) % 3 ∧ (q+1).factorization 2 = 1 ∧
      ∀ p : ℕ, p.Prime → p ∣ R → (q+1).factorization p = 1 := by
  let A := 2*R
  let M := 3*A^2
  have hA : 2 ≤ A := by have := hOdd.pos; dsimp [A]; omega
  have hAmod : A % 3 ≠ 1 := by
    dsimp [A]
    have hSmall := Nat.mod_lt R (by decide : 0 < (3:ℕ))
    have hCases : R % 3 = 0 ∨ R % 3 = 1 := by omega
    rcases hCases with h | h <;> rw [Nat.mul_mod, h] <;> decide
  have hA3 : (A-1).Coprime 3 := by
    apply Nat.Coprime.symm
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have hAdj : (A-1).Coprime A :=
    (Nat.coprime_self_sub_left (by omega : 1 ≤ A)).mpr (Nat.coprime_one_left _)
  have hCop : (A-1).Coprime M :=
    Nat.coprime_mul_iff_right.mpr ⟨hA3, hAdj.pow_right 2⟩
  have hM : M ≠ 0 := by dsimp only [M]; positivity
  obtain ⟨q, hqB, hq, hCong⟩ := Nat.forall_exists_prime_gt_and_modEq B hM hCop
  have hq3 : q % 3 = (2*R-1) % 3 := by
    have h := hCong.of_dvd (dvd_mul_right 3 (A^2))
    exact h
  have hTwoCoprime : Nat.Coprime 2 R := Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
    (Nat.not_even_iff_odd.mpr hOdd) (even_iff_two_dvd.mpr h)
  have hASq : Squarefree A :=
    (Nat.squarefree_mul hTwoCoprime).mpr ⟨Nat.prime_two.squarefree, hSquarefree⟩
  have hSucc : q+1 ≡ A [MOD M] := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ A)] using hCong.add_right 1
  have hEach (p : ℕ) (hp : p.Prime) (hpA : p ∣ A) : (q+1).factorization p = 1 := by
    have hpSquareM : p^2 ∣ M := (pow_dvd_pow_of_dvd hpA 2).mul_left 3
    have hpM : p ∣ M := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hpSquareM
    obtain ⟨_, hNoSq⟩ := (single_copy_iff hp hASq.ne_zero).mp
      (Nat.factorization_eq_one_of_squarefree hASq hp hpA)
    exact (single_copy_iff hp (by omega)).mpr
      ⟨(hSucc.dvd_iff hpM).mpr hpA, fun h => hNoSq ((hSucc.dvd_iff hpSquareM).mp h)⟩
  exact ⟨q, hqB, hq, hq3, hEach 2 Nat.prime_two (dvd_mul_right 2 R),
    fun p hp hpr => hEach p hp (hpr.mul_left 2)⟩

private theorem odd_mersenne_residue {p k : ℕ} (hp : p.Prime) (hk : p+1=2^k)
    (hOdd : Odd k) : Odd p ∧ p ≡ 1 [MOD 3] := by
  have hp2 := (mersenne_parameters hp hk).2.1
  have h3 : 3 ∣ 2^k+1 := dvd_pow_add_one_iff.mpr (by
    rw [show ((2:ℕ):ZMod 3) = -1 by decide, hOdd.neg_one_pow])
  rw [← hk, Nat.dvd_iff_mod_eq_zero] at h3
  exact ⟨hp.odd_of_ne_two (by omega), by change p%3=1%3; omega⟩

private theorem mersenne_product_facts {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ ∃ k : ℕ, p+1 = 2^k ∧ Odd k) :
    let R := ∏ p ∈ S, p
    Odd R ∧ Squarefree R ∧ R % 3 = 1 := by
  dsimp only
  have hEach (p : ℕ) (hp : p ∈ S) : Odd p ∧ p ≡ 1 [MOD 3] := by
    obtain ⟨hPrime, k, hPower, hOdd⟩ := hS p hp
    exact odd_mersenne_residue hPrime hPower hOdd
  have hResidues : Odd (∏ p ∈ S, p) ∧ (∏ p ∈ S, p) ≡ 1 [MOD 3] := by
    clear hS
    induction S using Finset.induction_on with
    | empty =>
      simpa only [prod_empty] using
        (⟨odd_one, Nat.ModEq.refl 1⟩ : Odd (1:ℕ) ∧ 1 ≡ 1 [MOD 3])
    | insert p s hNot ih =>
      rw [prod_insert hNot]
      obtain ⟨hsOdd, hsMod⟩ := ih fun r hr => hEach r (mem_insert_of_mem hr)
      obtain ⟨hpOdd, hpMod⟩ := hEach p (mem_insert_self _ _)
      exact ⟨hpOdd.mul hsOdd, by simpa only [one_mul] using hpMod.mul hsMod⟩
  have hSq : Squarefree (∏ p ∈ S, p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp).1 (hS q hq).1).mpr hne)
    · exact fun p hp => (hS p hp).1.squarefree
  exact ⟨hResidues.1, hSq, hResidues.2⟩

/-- An arbitrary finite collection of Mersenne primes with odd exponents
is compatible with one simple prime source and exact local valuations. -/
theorem simultaneous_mersenne_sources {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ ∃ k : ℕ, p+1 = 2^k ∧ Odd k) (B : ℕ) :
    ∃ q > B, q.Prime ∧ q % 3 = 1 ∧ (q+1).factorization 2 = 1 ∧
      ∀ p ∈ S, (q+1).factorization p = 1 := by
  let R := ∏ p ∈ S, p
  obtain ⟨hOdd, hSq, hR⟩ := mersenne_product_facts hS
  change Odd R at hOdd
  change R % 3 = 1 at hR
  obtain ⟨q, hB, hPrime, h3, h2, hV⟩ := many_prime_sources hOdd hSq (by omega) B
  have hA : (2*R)%3 = 2 := by rw [Nat.mul_mod, hR]
  have hRpos := hOdd.pos
  exact ⟨q, hB, hPrime, by omega, h2, fun p hp =>
    hV p (hS p hp).1 (dvd_prod_of_mem (fun x => x) hp)⟩

/-- The designated source of the prime three can also supply all the
chosen odd-exponent Mersenne primes with exact local valuations. -/
theorem simultaneous_mersenne_sources_with_three {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ ∃ k : ℕ, p+1 = 2^k ∧ Odd k) (B : ℕ) :
    ∃ q > B, q.Prime ∧ q % 3 = 2 ∧ (q+1).factorization 2 = 1 ∧
      (q+1).factorization 3 = 1 ∧ ∀ p ∈ S, (q+1).factorization p = 1 := by
  let R := ∏ p ∈ S, p
  obtain ⟨hOdd, hSq, hR⟩ := mersenne_product_facts hS
  change Odd R at hOdd
  change R % 3 = 1 at hR
  have hThree : Nat.Coprime 3 R := Nat.prime_three.coprime_iff_not_dvd.mpr (by
    rw [Nat.dvd_iff_mod_eq_zero, hR]
    decide)
  have hProdSq : Squarefree (3*R) :=
    (Nat.squarefree_mul hThree).mpr ⟨Nat.prime_three.squarefree, hSq⟩
  have hProdRes : (3*R)%3 = 0 := Nat.mul_mod_right _ _
  have hOddThree : Odd (3:ℕ) := by decide
  obtain ⟨q, hB, hPrime, h3, h2, hV⟩ := many_prime_sources (hOddThree.mul hOdd) hProdSq
    (by rw [hProdRes]; decide) B
  have hA : (2*(3*R))%3 = 0 := by rw [Nat.mul_mod, hProdRes, Nat.mul_zero, Nat.zero_mod]
  have hRpos := hOdd.pos
  exact ⟨q, hB, hPrime, by omega, h2, hV 3 Nat.prime_three (dvd_mul_right 3 R),
    fun p hp => hV p (hS p hp).1 ((dvd_prod_of_mem (fun x => x) hp).mul_left 3)⟩

#print axioms many_prime_sources
#print axioms simultaneous_mersenne_sources
#print axioms simultaneous_mersenne_sources_with_three

end Erdos1052MersenneSources
