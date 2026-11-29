import PrimeEnvelope

/-! Local payment at the factorial threshold is equivalent to two exact
collections of constraints on prefixes of the base-p digit words. -/

namespace Erdos396PrimeEnvelope

open Finset Erdos396PowerShift Erdos396Witness

def FullCarries (p m n : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ m → p^i ≤ n%p^i+n%p^i

def PrefixDominates (p m k n : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ m → k%p^i ≤ n%p^i

theorem full_carries_iff {p m n : ℕ} (prime : p.Prime) (short : n<p^m) :
    m ≤ n.centralBinom.factorization p ↔ FullCarries p m n := by
  rw [central_valuation prime (double_lt_next_prime_power prime short)]
  let J := Ico 1 (m+1)
  let F := J.filter (fun i => p^i ≤ n%p^i+n%p^i)
  change m ≤ F.card ↔ _
  have jcard : J.card=m := by unfold J; simp [Nat.card_Ico]
  constructor
  · intro h i pos top
    have eq : F=J := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (jcard.symm ▸ h)
    have mem : i∈F := by rw [eq]; exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
    exact (Finset.mem_filter.mp mem).2
  · intro h
    have eq : F=J := Finset.filter_eq_self.mpr (fun i hi =>
      h i (by have := (Finset.mem_Ico.mp hi).1; omega) (by have := (Finset.mem_Ico.mp hi).2; omega))
    rw [eq,jcard]

private theorem no_borrow_iff {k n a : ℕ} (kn : k ≤ n) (ap : 0 < a) :
    ¬a ≤ k%a+(n-k)%a ↔ k%a ≤ n%a := by
  have mod := Nat.add_mod k (n-k) a
  rw [show k+(n-k)=n by omega] at mod
  constructor
  · intro small
    rw [Nat.mod_eq_of_lt (lt_of_not_ge small)] at mod
    omega
  · intro upper bad
    have p := Nat.mod_lt k ap
    have q := Nat.mod_lt (n-k) ap
    have small : k%a+(n-k)%a-a < a := by omega
    rw [Nat.mod_eq_sub_mod bad,Nat.mod_eq_of_lt small] at mod
    omega

theorem choose_unit_iff {p m n k : ℕ} (prime : p.Prime) (short : n<p^m) (kn : k ≤ n) :
    (n.choose k).factorization p=0 ↔ PrefixDominates p m k n := by
  by_cases zero : n=0
  · subst n
    have : k=0 := by omega
    subst k
    simp [PrefixDominates]
  have dbl := double_lt_next_prime_power prime short
  have nb : n < p^(m+1) := by omega
  have lt := (Nat.log_lt_iff_lt_pow prime.one_lt zero).mpr nb
  rw [Nat.factorization_choose prime kn lt,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  constructor
  · intro h i ip im
    have mem : i ∈ Ico 1 (m+1) := Finset.mem_Ico.mpr ⟨by omega,by omega⟩
    exact (no_borrow_iff kn (pow_pos prime.pos _)).mp (h mem)
  · intro h i hi
    have b := Finset.mem_Ico.mp hi
    exact (no_borrow_iff kn (pow_pos prime.pos _)).mpr (h i (by omega) (by omega))

theorem paid_at_factorial_threshold_iff {p m n k : ℕ} (prime : p.Prime)
    (short : n<p^m) (kn : k ≤ n) (mk : k.factorial.factorization p=m) :
    (n.descFactorial k).factorization p ≤ n.centralBinom.factorization p ↔
      FullCarries p m n ∧ PrefixDominates p m k n := by
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos kn).ne',
    Finsupp.add_apply,mk,← full_carries_iff prime short,← choose_unit_iff prime short kn]
  constructor
  · intro paid
    have upper := central_below_prime_power prime short
    exact ⟨by omega,by omega⟩
  · rintro ⟨full,unit⟩
    rwa [unit,add_zero]

end Erdos396PrimeEnvelope

#print axioms Erdos396PrimeEnvelope.full_carries_iff
#print axioms Erdos396PrimeEnvelope.choose_unit_iff
#print axioms Erdos396PrimeEnvelope.paid_at_factorial_threshold_iff
