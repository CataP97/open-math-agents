import ChainBalance
import NaturalChains

/-! The two seed-size ranges give a uniform bound for a single-chain support. -/

namespace Erdos1052ChainResidues

open Finset Function

private theorem iterated_nat_jump_ge_index {A q : ℕ} (hA : 2 ≤ A) (hq : 2 ≤ q) (j : ℕ) :
    j+1 ≤ (natJump A)^[j] q := by
  induction j with
  | zero => simpa using (show 1 ≤ q by omega)
  | succ j ih =>
    have hTwo := iterated_nat_jump_ge_two hA hq j
    have hMul : 2*((natJump A)^[j] q) ≤ A*((natJump A)^[j] q) := Nat.mul_le_mul_right _ hA
    rw [iterate_succ_apply']
    dsimp [natJump]
    omega

/-- A whole simple support consisting of a single fixed-jump prime chain has
uniformly bounded length for a fixed core and its unitary divisor sum. -/
theorem uniform_one_chain_length {c U a A q L : ℕ}
    (hc : 0 < c) (hU : 0 < U) (hq : 3 ≤ q) (hA : 3 ≤ A)
    (hPrimes : ∀ j < L, ((natJump A)^[j] q).Prime)
    (hRange : ∀ j < L, (natJump A)^[j] q ≤ (2^a+1)*U)
    (hBalance :
      (∏ j ∈ range L, (((jump (A:ℚ))^[j] (q:ℚ))+1)/((jump (A:ℚ))^[j] (q:ℚ))) =
        balanceGain c U (2^a)) :
    L ≤ max ((4*c*(4*U+1)+1)*U) (2*U*(4*U+1)+1) := by
  cases L with
  | zero => exact Nat.zero_le _
  | succ L =>
    by_cases hLarge : 4*c*(4*U+1) ≤ 2^a
    · have hMultiplier := jump_bound_from_one_chain hc hU hq (by omega : 2 ≤ A)
        hLarge L hBalance
      have hLength := prime_chain_length_le_multiplier_sub_one hA (by omega : 2 ≤ q) hPrimes
      exact hLength.trans ((Nat.sub_le _ _).trans (hMultiplier.trans (le_max_right _ _)))
    · have hEndpoint : L+1 ≤ (2^a+1)*U :=
        (iterated_nat_jump_ge_index (by omega : 2 ≤ A) (by omega : 2 ≤ q) L).trans
          (hRange L (by omega))
      have hBound : (2^a+1)*U ≤ (4*c*(4*U+1)+1)*U :=
        Nat.mul_le_mul_right _ (by omega)
      exact hEndpoint.trans (hBound.trans (le_max_left _ _))

private theorem nat_chain_strict_mono {A q : ℕ} (hA : 2 ≤ A) (hq : 2 ≤ q) :
    StrictMono (fun j => (natJump A)^[j] q) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have hTwo := iterated_nat_jump_ge_two hA hq j
  have hMul : 2*((natJump A)^[j] q) ≤ A*((natJump A)^[j] q) := Nat.mul_le_mul_right _ hA
  rw [iterate_succ_apply']
  dsimp [natJump]
  omega

/-- This subclass satisfies the same integer product equation as the desk
step, with U equal to the unitary divisor sum of the fixed odd core. -/
theorem one_chain_support_bound {c U a A q L : ℕ} {S : Finset ℕ}
    (hc : 0 < c) (hU : 0 < U) (hq : 3 ≤ q) (hA : 3 ≤ A)
    (hSupport : S=(range L).image (fun j => (natJump A)^[j] q))
    (hS : S ⊆ Icc 3 ((2^a+1)*U)) (hPrimes : ∀ p ∈ S, p.Prime)
    (hBalance :
      ((2^a+1)*U)*(∏ p ∈ S, (p+1)) = (2*(2^a*c))*(∏ p ∈ S, p)) :
    S.card ≤ max ((4*c*(4*U+1)+1)*U) (2*U*(4*U+1)+1) := by
  have hSmallA : 2 ≤ A := hA.trans' (by decide)
  have hSmallQ : 2 ≤ q := hq.trans' (by decide)
  have hMono := nat_chain_strict_mono hSmallA hSmallQ
  have hMem (j : ℕ) (hj : j<L) : (natJump A)^[j] q ∈ S := by
    rw [hSupport]
    exact mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩
  have hProd : 0 < ∏ p ∈ S, (p:ℚ) := prod_pos fun p hp => by exact_mod_cast (hPrimes p hp).pos
  have hGain : (∏ p ∈ S, (((p:ℚ)+1)/p)) = balanceGain c U (2^a) := by
    rw [prod_div_distrib]
    apply (div_eq_iff hProd.ne').mpr
    have hR := congrArg (fun n : ℕ => (n : ℚ)) hBalance
    push_cast at hR
    have hU0 : (U:ℚ) ≠ 0 := by exact_mod_cast hU.ne'
    have hX0 : (2:ℚ)^a+1 ≠ 0 := by positivity
    dsimp [balanceGain]
    push_cast
    field_simp [hU0,hX0]
    linear_combination hR
  have hRatio :
      (∏ j ∈ range L, (((jump (A:ℚ))^[j] (q:ℚ))+1)/((jump (A:ℚ))^[j] (q:ℚ))) =
        balanceGain c U (2^a) := by
    calc
      _ = ∏ j ∈ range L, (((((natJump A)^[j] q : ℕ) : ℚ)+1)/(((natJump A)^[j] q : ℕ) : ℚ)) := by
        apply prod_congr rfl
        intro j _
        rw [cast_nat_iterate hSmallA hSmallQ]
      _ = ∏ p ∈ S, (((p:ℚ)+1)/p) := by rw [hSupport, prod_image hMono.injective.injOn]
      _ = _ := hGain
  rw [hSupport,card_image_of_injOn hMono.injective.injOn,card_range]
  exact uniform_one_chain_length hc hU hq hA (fun j hj => hPrimes _ (hMem j hj))
    (fun j hj => (mem_Icc.mp (hS (hMem j hj))).2) hRatio

/-- Factorization of the binary seed from the unitary divisor sum of the odd core. -/
theorem seed_unitary_factorization {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) =
      (2^a+1)*(∏ p ∈ c.primeFactors, (1+p^c.factorization p)) := by
  have hTwo : 2 ∉ c.primeFactors := fun h =>
    hc.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors h)
  have hFact := Nat.factorization_mul (pow_ne_zero a (by decide : (2:ℕ) ≠ 0)) hc.pos.ne'
  have hValTwo : (2^a*c).factorization 2=a := by
    rw [hFact,Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd hc.not_two_dvd_nat,add_zero]
  rw [Nat.primeFactors_mul (pow_ne_zero a (by decide : (2:ℕ) ≠ 0)) hc.pos.ne',
    Nat.primeFactors_prime_pow ha.ne' Nat.prime_two, Finset.singleton_union, prod_insert hTwo,
    hValTwo, Nat.add_comm 1 (2^a)]
  congr 1
  apply prod_congr rfl
  intro p hp
  have hPrime := Nat.prime_of_mem_primeFactors hp
  have hNot : ¬p ∣ 2^a := by
    intro hd
    have hEq := (Nat.prime_dvd_prime_iff_eq hPrime Nat.prime_two).mp (hPrime.dvd_of_dvd_pow hd)
    exact hTwo (hEq ▸ hp)
  rw [hFact,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hNot,zero_add]

/-- The exact exceptional filter from the assigned step is uniformly
bounded in completions whose simple support is a single fixed-jump chain. -/
theorem exceptional_jumps_bounded_in_one_chain (c : ℕ) (hc : Odd c) :
    ∃ K : ℕ, ∀ a A q L : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      let d := fun p : ℕ => ordCompl[2] (1+p)
      let E := S.filter (fun p => d p ∈ S ∧ 32 ∣ 1+p)
      0 < a → 3 ≤ A → 3 ≤ q →
      S=(range L).image (fun j => (natJump A)^[j] q) →
      S ⊆ Icc 3 u → (∀ p ∈ S, p.Prime) →
      u*(∏ p ∈ S, (1+p))=(2*b)*(∏ p ∈ S, p) →
      (E.filter (fun p => d p ∈ E ∧ ¬ 5 ∣ (1+p).factorization 2)).card ≤ K := by
  let U := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  have hU : 0 < U := prod_pos fun p _ => by positivity
  refine ⟨max ((4*c*(4*U+1)+1)*U) (2*U*(4*U+1)+1),?_⟩
  intro a A q L S
  dsimp only
  intro ha hA hq hSupport hS hPrime hBalance
  rw [seed_unitary_factorization ha hc] at hS hBalance
  have hShift : (∏ p ∈ S, (p+1)) = ∏ p ∈ S, (1+p) :=
    prod_congr rfl (fun p _ => Nat.add_comm p 1)
  rw [← hShift] at hBalance
  have hBound := one_chain_support_bound hc.pos hU hq hA hSupport hS hPrime hBalance
  exact (card_filter_le _ _).trans ((card_filter_le _ _).trans hBound)

#print axioms uniform_one_chain_length
#print axioms one_chain_support_bound
#print axioms seed_unitary_factorization
#print axioms exceptional_jumps_bounded_in_one_chain

end Erdos1052ChainResidues
