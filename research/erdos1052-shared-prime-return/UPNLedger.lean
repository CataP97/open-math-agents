import ReturnPower
import OMAReductions.R_Erdos1052_erdos_1052_R2

/-! Exact prime valuations for a shared binary seed prime. -/

namespace Erdos1052SharedPrimeReturn

open Finset OMA.R_Erdos1052_erdos_1052_R2

/-- The p-adic intake from all components other than the binary component and
one specified simple donor. -/
def otherIntake (n p q : ℕ) : ℕ :=
  ∑ r ∈ (n.primeFactors.erase 2).erase q, (r^n.factorization r+1).factorization p

theorem source_ledger {n p q f e : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp2 : p ≠ 2) (seed : p ∣ 2^n.factorization 2+1)
    (seedOnce : ¬ p^2 ∣ 2^n.factorization 2+1)
    (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (simple : n.factorization q = 1)
    (returnEdge : q+1 = 2^e*p^f) : n.factorization p = 1+f+otherIntake n p q := by
  let F (r : ℕ) := r^n.factorization r+1
  have seedVal : (F 2).factorization p = 1 := by
    have hone : 1 ≤ (F 2).factorization p := hp.factorization_pos_of_dvd (Nat.succ_ne_zero _) seed
    have hnonzero : F 2 ≠ 0 := Nat.succ_ne_zero _
    have hnot : ¬ (2:ℕ) ≤ (F 2).factorization p :=
      fun h => seedOnce ((hp.pow_dvd_iff_le_factorization hnonzero).mpr h)
    exact le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hnot)) hone
  have nothing : (2:ℕ).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have h2Support : 2 ∈ n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    intro h0
    rw [h0] at seed
    have hd : p ∣ 2 := by simpa using seed
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  obtain ⟨hnpos,hbalance⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hbalance
  have hprod : (∏ r ∈ n.primeFactors, F r) = 2*n := by
    simpa only [F,Nat.add_comm 1] using hbalance
  have hledger := congrArg (fun m : ℕ => m.factorization p) hprod
  change (∏ r ∈ n.primeFactors, F r).factorization p = (2*n).factorization p at hledger
  rw [Nat.factorization_prod_apply (fun r _ => Nat.succ_ne_zero _),
    Nat.factorization_mul (by decide) hnpos.ne',Finsupp.add_apply,nothing,zero_add] at hledger
  have hqVal : (F q).factorization p = f := by
    rw [show F q = q+1 by simp only [F,simple,pow_one],returnEdge,
      Nat.factorization_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ hp.ne_zero),Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply,nsmul_eq_mul,nothing,mul_zero,zero_add,
      Nat.factorization_pow_self hp]
  have hqErase := Finset.mem_erase.mpr ⟨hq2,hq⟩
  rw [← Finset.add_sum_erase _ _ h2Support,← Finset.add_sum_erase _ _ hqErase,seedVal,hqVal] at hledger
  simpa only [otherIntake,F,add_assoc] using hledger.symm

/-- Under the registered hypotheses, a pure return to the shared prime
requires additional odd suppliers except in the local 3², 5, 3 pattern. -/
theorem returning_supplier {n p q f length : ℕ} {x edge : ℕ → ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime) (hp2 : p ≠ 2)
    (seed : p ∣ 2^n.factorization 2+1) (seedOnce : ¬ p^2 ∣ 2^n.factorization 2+1)
    (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (simple : n.factorization q = 1)
    (hf : 0 < f) (hL : 2 ≤ length) (first : x 0 = p^n.factorization p)
    (tail : x (length-1) = q) (last : x length = p^f)
    (positive : ∀ i < length, 0 < edge i)
    (steps : ∀ i < length, x i + 1 = 2^edge i * x (i+1)) :
    2*f ≤ n.factorization p ∧
    (otherIntake n p q = 0 → p = 3 ∧ n.factorization p = 2 ∧ f = 1 ∧ length = 2 ∧ q = 5) ∧
    (p ≠ 3 → n.factorization p ≤ 2*otherIntake n p q+1 ∧
      ∃ r ∈ (n.primeFactors.erase 2).erase q, p ∣ r^n.factorization r+1) := by
  have hreturn := steps (length-1) (by omega)
  rw [show (length-1+1) = length by omega,tail,last] at hreturn
  have ledger := source_ledger hn hp hp2 seed seedOnce hq hq2 simple hreturn
  obtain ⟨hbound,heq⟩ := seed_return hp hp2 seed hf (by omega) hL first last positive steps
  refine ⟨hbound,?_,?_⟩
  · intro hzero
    have hf1 : f = 1 := by omega
    obtain ⟨hp3,hd2,_,hL2,hx1,_,_⟩ := heq (by omega)
    have hindex : length-1=1 := by omega
    rw [hindex] at tail
    exact ⟨hp3,hd2,hf1,hL2,tail.symm.trans hx1⟩
  · intro hp3
    have hlt : 2*f < n.factorization p := by
      refine lt_of_le_of_ne hbound fun h => hp3 (heq h).1
    have hpos : 0 < otherIntake n p q := by omega
    refine ⟨by omega,?_⟩
    by_contra! hNone
    have hzero : otherIntake n p q = 0 := by
      unfold otherIntake
      exact Finset.sum_eq_zero (fun r hr => Nat.factorization_eq_zero_of_not_dvd (hNone r hr))
    omega

#print axioms source_ledger
#print axioms returning_supplier

end Erdos1052SharedPrimeReturn
