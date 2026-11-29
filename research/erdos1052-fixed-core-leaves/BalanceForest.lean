import DyadicForest
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.LucasLehmer

/-! Exact multiplicative budgets for the simple-prime forest. -/

namespace Erdos1052FixedCoreLeaves

open Finset

/-- Divisibility by a simple prime can occur in at most one successor. -/
theorem right_unique_of_balance {b u : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p≠2 ∧ ¬ p∣b)
    (hEq : u*(∏ q ∈ S, (q+1))=(2*b)*(∏ q ∈ S, q)) :
    Relator.RightUnique (Parent S) := by
  intro p q r hQ hR
  obtain ⟨hpS,hq,hpq⟩ := hQ
  obtain ⟨_,hr,hpr⟩ := hR
  obtain ⟨hp,hp2,hpB⟩ := hS p hpS
  by_contra hNe
  have hErased : p ∣ ∏ z ∈ S.erase q, (z+1) :=
    hpr.trans (dvd_prod_of_mem (fun z => z+1) (mem_erase.mpr ⟨fun h => hNe h.symm,hr⟩))
  have hSucc : p^2 ∣ ∏ z ∈ S, (z+1) := by
    rw [←prod_erase_mul S (fun z => z+1) hq, pow_two]
    exact Nat.mul_dvd_mul hErased hpq
  have hDvd : p^2 ∣ (2*b)*(∏ z ∈ S, z) := hEq ▸ hSucc.mul_left u
  have hpNoTwo : ¬ p∣2 := fun h =>
    (Nat.dvd_prime Nat.prime_two).mp h |>.elim hp.ne_one hp2
  have hpCoprime : (p^2).Coprime (2*b) :=
    ((hp.coprime_iff_not_dvd.mpr hpNoTwo).mul_right
      (hp.coprime_iff_not_dvd.mpr hpB)).pow_left 2
  have hSqFree : Squarefree (∏ z ∈ S, z) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro a ha z hz haZ
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS a ha).1 (hS z hz).1).mpr haZ)
    · exact fun q hq => (hS q hq).1.squarefree
  have hpD := hpCoprime.dvd_of_dvd_mul_left hDvd
  exact hp.ne_one (Nat.isUnit_iff.mp (hSqFree p (by simpa [pow_two] using hpD)))

/-- The odd factors of the terminal successors, counted with multiplicity,
divide the fixed odd core. -/
theorem terminal_product_dvd_core {c a u : ℕ} {S : Finset ℕ} (U : ℕ)
    (hS : ∀ p ∈ S, p.Prime)
    (hEq : u*(∏ q ∈ S, (q+1))=(2*(2^a*c))*(∏ q ∈ S, q)) :
    (∏ q ∈ terminalsBelow S U, ordCompl[2] (q+1)) ∣ c := by
  let T := terminalsBelow S U
  let P := ∏ q ∈ T, ordCompl[2] (q+1)
  have hSub : T ⊆ S := fun _ h => (mem_terminalsBelow.mp h).1
  have hTerm : P ∣ ∏ q ∈ T, (q+1) :=
    prod_dvd_prod_of_dvd _ _ (fun q _ => Nat.ordCompl_dvd (q+1) 2)
  have hAll : P ∣ ∏ q ∈ S, (q+1) :=
    hTerm.trans (prod_dvd_prod_of_subset T S (fun q => q+1) hSub)
  have hRight : P ∣ (2*(2^a*c))*(∏ q ∈ S, q) := hEq ▸ hAll.mul_left u
  have hTwo : P.Coprime 2 :=
    Nat.Coprime.prod_left fun q _ => (Nat.coprime_ordCompl Nat.prime_two (Nat.succ_ne_zero _)).symm
  have hSimple : P.Coprime (∏ q ∈ S, q) := by
    apply Nat.Coprime.prod_right
    intro p hp
    apply Nat.Coprime.prod_left
    intro q hq
    apply Nat.Coprime.symm
    apply (hS p hp).coprime_iff_not_dvd.mpr
    intro h
    exact (mem_terminalsBelow.mp hq).2.2 p hp (h.trans (Nat.ordCompl_dvd (q+1) 2))
  have hCorePower : P ∣ 2*(2^a*c) := hSimple.dvd_of_dvd_mul_right hRight
  rw [←mul_assoc,←pow_succ'] at hCorePower
  exact (hTwo.pow_right (a+1)).dvd_of_dvd_mul_left hCorePower

private theorem omega_product {α : Type*} (T : Finset α) (f : α → ℕ)
    (h0 : ∀ t ∈ T, f t ≠ 0) :
    (∏ t ∈ T, f t).primeFactorsList.length = ∑ t ∈ T, (f t).primeFactorsList.length := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hUnseen ih =>
    have hTail : ∀ t ∈ T, f t ≠ 0 := fun t h => h0 t (mem_insert_of_mem h)
    have hHead := h0 x (mem_insert_self _ _)
    rw [prod_insert hUnseen,sum_insert hUnseen,
      (Nat.perm_primeFactorsList_mul hHead (prod_ne_zero_iff.mpr hTail)).length_eq,
      List.length_append,ih hTail]

private theorem omega_pos {m : ℕ} (h0 : m ≠ 0) (h1 : m ≠ 1) :
    1 ≤ m.primeFactorsList.length := by
  by_contra h
  have hLen : m.primeFactorsList.length=0 := by omega
  have hNil := List.length_eq_zero_iff.mp hLen
  exact h1 (by simpa [hNil] using (Nat.prod_primeFactorsList h0).symm)

theorem nonmersenne_terminal_bound {c a u : ℕ} {S : Finset ℕ} (U : ℕ)
    (hc : c ≠ 0) (hS : ∀ p ∈ S, p.Prime)
    (hEq : u*(∏ q ∈ S, (q+1))=(2*(2^a*c))*(∏ q ∈ S, q)) :
    ((terminalsBelow S U).filter (fun q => ordCompl[2](q+1) ≠ 1)).card ≤
      c.primeFactorsList.length := by
  let T := terminalsBelow S U
  let f (q : ℕ) := ordCompl[2](q+1)
  have hF (q : ℕ) : f q ≠ 0 := (Nat.ordCompl_pos 2 (Nat.succ_ne_zero q)).ne'
  have hDvd : (∏ q ∈ T, f q) ∣ c := terminal_product_dvd_core U hS hEq
  have hSublist := (Nat.primeFactorsList_sublist_of_dvd hDvd hc).length_le
  rw [omega_product T f (fun q _ => hF q)] at hSublist
  refine le_trans ?_ hSublist
  change (T.filter (fun q => f q ≠ 1)).card ≤ ∑ q ∈ T, (f q).primeFactorsList.length
  calc
    _ = ∑ q ∈ T, if f q ≠ 1 then 1 else 0 := by
      rw [←sum_filter]
      simp
    _ ≤ _ := sum_le_sum fun q _ => by
      split_ifs with hNe
      · exact omega_pos (hF q) hNe
      · exact Nat.zero_le _

def primeExponentsThrough (U : ℕ) : Finset ℕ :=
  (range (Nat.log 2 (U+1)+1)).filter Nat.Prime

private theorem prime_exponent_of_terminal {q : ℕ} (hq : q.Prime)
    (hPure : ordCompl[2](q+1)=1) :
    ((q+1).factorization 2).Prime := by
  have hPow := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
  rw [hPure,mul_one] at hPow
  change 2^(q+1).factorization 2=q+1 at hPow
  apply Nat.Prime.of_mersenne
  simpa [mersenne,hPow] using hq

/-- Pure terminals correspond injectively to prime exponents at most log₂(U+1). -/
theorem mersenne_terminal_bound {S : Finset ℕ} (U : ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    ((terminalsBelow S U).filter (fun q => ordCompl[2](q+1)=1)).card ≤
      (primeExponentsThrough U).card := by
  apply card_le_card_of_injOn (fun q : ℕ => (q+1).factorization 2)
  · intro q hq
    obtain ⟨hqT,hqPure⟩ := mem_filter.mp hq
    obtain ⟨hqS,hqB,_⟩ := mem_terminalsBelow.mp hqT
    have hPow := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
    rw [hqPure,mul_one] at hPow
    change 2^(q+1).factorization 2=q+1 at hPow
    have hK := Nat.le_log_of_pow_le Nat.one_lt_two
      (show 2^(q+1).factorization 2≤U+1 from hPow.symm ▸ Nat.add_le_add_right hqB 1)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hK),prime_exponent_of_terminal (hS q hqS) hqPure⟩
  · intro q hq r hr hEq
    have hQ := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
    have hR := Nat.ordProj_mul_ordCompl_eq_self (r+1) 2
    rw [(mem_filter.mp hq).2,mul_one] at hQ
    rw [(mem_filter.mp hr).2,mul_one] at hR
    change 2^(q+1).factorization 2=q+1 at hQ
    change 2^(r+1).factorization 2=r+1 at hR
    change (q+1).factorization 2=(r+1).factorization 2 at hEq
    rw [hEq,hR] at hQ
    omega

theorem balanced_terminal_card {c a u : ℕ} {S : Finset ℕ} (U : ℕ)
    (hc : c ≠ 0) (hS : ∀ p ∈ S, p.Prime)
    (hEq : u*(∏ q ∈ S, (q+1))=(2*(2^a*c))*(∏ q ∈ S, q)) :
    (terminalsBelow S U).card ≤ (primeExponentsThrough U).card + c.primeFactorsList.length := by
  rw [←card_filter_add_card_filter_not (s := terminalsBelow S U) (fun q => ordCompl[2](q+1)=1)]
  exact Nat.add_le_add (mersenne_terminal_bound U hS) (nonmersenne_terminal_bound U hc hS hEq)

/-- The fixed-core equation gives an effective bound on every dyadic shell. -/
theorem balanced_shell_card {c a u : ℕ} {S : Finset ℕ} (A : ℕ)
    (hc : c ≠ 0)
    (hS : ∀ p ∈ S, p.Prime ∧ p≠2 ∧ ¬ p∣2^a*c)
    (hEq : u*(∏ q ∈ S, (q+1))=(2*(2^a*c))*(∏ q ∈ S, q)) :
    (shell S A).card ≤ (primeExponentsThrough (2*A)).card + c.primeFactorsList.length := by
  have hPrime p hp := (hS p hp).1
  exact (shell_card_le_terminals (fun p hp => ⟨hPrime p hp,(hS p hp).2.1⟩)
    (right_unique_of_balance hS hEq) A).trans (balanced_terminal_card _ hc hPrime hEq)

#print axioms Erdos1052FixedCoreLeaves.right_unique_of_balance
#print axioms Erdos1052FixedCoreLeaves.terminal_product_dvd_core
#print axioms Erdos1052FixedCoreLeaves.balanced_shell_card

end Erdos1052FixedCoreLeaves
