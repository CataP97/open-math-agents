import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1
import Mathlib

/-! Further restrictions in the thin 7933 branch. -/

namespace Erdos1052ThinDepth
def AllowedSmall (q : ℕ) : Prop :=
  q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967

theorem kernel_div {p k : ℕ}
    (zero : (65537 : ZMod p) ^ (2 ^ k) + 1 = 0) :
    p ∣ 65537 ^ (2 ^ k) + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  push_cast
  exact zero

private theorem odd_dvd_of_dvd_twice {p n : ℕ} (prime : p.Prime) (odd : p ≠ 2)
    (divides : p ∣ 2 * n) : p ∣ n :=
  (prime.dvd_mul.mp divides).resolve_left
    (fun h => odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h))
end Erdos1052ThinDepth

namespace Erdos1052RepeatedValuation
open Finset
theorem exponent_sum_of_balance {n q : ℕ} (nz : n ≠ 0) (prime : q.Prime) (odd : q ≠ 2)
    (balance : (∏ p ∈ n.primeFactors, (1+p^n.factorization p))=2*n) :
    n.factorization q = ∑ p ∈ n.primeFactors, (p^n.factorization p+1).factorization q := by
  have two : (2 : ℕ).factorization q=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h))
  symm
  calc
    _ = ∑ p ∈ n.primeFactors, (1+p^n.factorization p).factorization q :=
      Finset.sum_congr rfl fun p _ => by rw [Nat.add_comm (p^n.factorization p) 1]
    _ = _ := by
      rw [← Nat.factorization_prod_apply (g := fun p => 1+p^n.factorization p) (fun p _ => by omega)]
      rw [balance,Nat.factorization_mul (by decide : 2≠0) nz,Finsupp.add_apply,two,zero_add]
end Erdos1052RepeatedValuation

/- Known low-window factors at four later depths. -/
namespace Erdos1052ThinDepth

def LowPrime (k p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ p ∣ 65537 ^ (2 ^ k) + 1 ∧ ¬ 2 ^ (k + 16) ∣ p - 1

private theorem prime_341114881 : Nat.Prime 341114881 := by
  refine lucas_primality 341114881 (11 : ZMod 341114881) (by reduce_mod_char)
    (fun q hq hd => ?_)
  rw [show 341114881 - 1 = [2^16, 3^1, 5^1, 347^1].prod by decide] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 341114881) ^ 170557440 ≠ 1
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 341114881) ^ 113704960 ≠ 1
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 341114881) ^ 68222976 ≠ 1
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 347)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 341114881) ^ 983040 ≠ 1
    reduce_mod_char
    decide

theorem root_at_10 : LowPrime 10 341114881 := by
  refine ⟨prime_341114881, by decide, ?_, by decide⟩
  apply kernel_div
  change (65537 : ZMod 341114881) ^ 1024 + 1 = 0
  reduce_mod_char

private theorem prime_730882049 : Nat.Prime 730882049 := by
  refine lucas_primality 730882049 (3 : ZMod 730882049) (by reduce_mod_char)
    (fun q hq hd => ?_)
  rw [show 730882049 - 1 = [2^13, 13^1, 6863^1].prod by decide] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 730882049) ^ 365441024 ≠ 1
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 730882049) ^ 56221696 ≠ 1
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 6863)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 730882049) ^ 106496 ≠ 1
    reduce_mod_char
    decide

theorem root_at_11 : LowPrime 11 730882049 := by
  refine ⟨prime_730882049, by decide, ?_, by decide⟩
  apply kernel_div
  change (65537 : ZMod 730882049) ^ 2048 + 1 = 0
  reduce_mod_char

private theorem prime_4513793 : Nat.Prime 4513793 := by
  refine lucas_primality 4513793 (3 : ZMod 4513793) (by reduce_mod_char)
    (fun q hq hd => ?_)
  rw [show 4513793 - 1 = [2^13, 19^1, 29^1].prod by decide] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 4513793) ^ 2256896 ≠ 1
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 4513793) ^ 237568 ≠ 1
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 4513793) ^ 155648 ≠ 1
    reduce_mod_char
    decide

theorem root_at_12 : LowPrime 12 4513793 := by
  refine ⟨prime_4513793, by decide, ?_, by decide⟩
  apply kernel_div
  change (65537 : ZMod 4513793) ^ 4096 + 1 = 0
  reduce_mod_char

private theorem prime_3604481 : Nat.Prime 3604481 := by
  refine lucas_primality 3604481 (3 : ZMod 3604481) (by reduce_mod_char)
    (fun q hq hd => ?_)
  rw [show 3604481 - 1 = [2^16, 5^1, 11^1].prod by decide] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 3604481) ^ 1802240 ≠ 1
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 3604481) ^ 720896 ≠ 1
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 3604481) ^ 327680 ≠ 1
    reduce_mod_char
    decide

theorem root_at_15 : LowPrime 15 3604481 := by
  refine ⟨prime_3604481, by decide, ?_, by decide⟩
  apply kernel_div
  change (65537 : ZMod 3604481) ^ 32768 + 1 = 0
  reduce_mod_char

theorem prime_170557441 : Nat.Prime 170557441 := by
  refine lucas_primality 170557441 (11 : ZMod 170557441) (by reduce_mod_char)
    (fun q hq hd => ?_)
  rw [show 170557441 - 1 = [2^15, 3^1, 5^1, 347^1].prod by decide] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441) ^ 85278720 ≠ 1
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441) ^ 56852480 ≠ 1
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441) ^ 34111488 ≠ 1
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 347)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441) ^ 491520 ≠ 1
    reduce_mod_char
    decide

end Erdos1052ThinDepth

/- Simple low-window factors and saturation in the high-depth cases. -/
namespace Erdos1052ThinDepth

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1
  (fermat_component)

private theorem simple_outside {n p : ℕ} {S : Finset ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (prime : p.Prime) (odd : p ≠ 2) (divides : p ∣ n) (outside : p ∉ S) :
    n.factorization p = 1 := by
  have pos := prime.factorization_pos_of_dvd perfect.2.ne' divides
  by_contra! other
  have square := (prime.pow_dvd_iff_le_factorization perfect.2.ne').mpr
    (show 2 ≤ n.factorization p by omega)
  exact outside ((repeated p).mpr ⟨prime, odd, square⟩)

private theorem low_simple {n k p : ℕ} {S : Finset ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (seed : 65537 ∈ S) (depth : padicValNat 2 (n.factorization 65537) = k)
    (high : ∀ r ∈ S, r ∣ 65537 ^ (2 ^ k) + 1 → 2 ^ (k + 16) ∣ r - 1)
    (root : LowPrime k p) : p ∣ n ∧ n.factorization p = 1 := by
  obtain ⟨prime, odd, part, low⟩ := root
  have core := fermat_component perfect.2.ne' (by norm_num)
    ((repeated 65537).mp seed).2.2 (prod_eq_two_mul perfect)
  rw [depth] at core
  have divides := odd_dvd_of_dvd_twice prime odd (part.trans core)
  exact ⟨divides,simple_outside perfect repeated prime odd divides (fun mem => low (high p mem part))⟩

private theorem successor {n p q : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (prime : p.Prime) (pn : p ∣ n) (qp : q.Prime) (odd : q ≠ 2)
    (next : q ∣ 1 + p ^ n.factorization p) : q ∣ n := by
  have mem := Nat.mem_primeFactors.mpr ⟨prime, pn, perfect.2.ne'⟩
  have term := Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) mem
  rw [prod_eq_two_mul perfect] at term
  exact odd_dvd_of_dvd_twice qp odd (next.trans term)

private theorem no_simple_two_mod_three {n p : ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (three : n.factorization 3 = 1) (five : n.factorization 5 = 1) (fd : 5 ∣ n)
    (prime : p.Prime) (pd : p ∣ n) (p5 : p ≠ 5) (simple : n.factorization p = 1) :
    p % 3 ≠ 2 := by
  intro res
  have m := Nat.mem_primeFactors.mpr ⟨prime, pd, perfect.2.ne'⟩
  have m5 := Nat.mem_primeFactors.mpr ⟨by norm_num, fd, perfect.2.ne'⟩
  have sub : ({p,5} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset m (Finset.singleton_subset_iff.mpr m5)
  have components := Finset.prod_dvd_prod_of_subset _ _ (fun r => 1 + r ^ n.factorization r) sub
  rw [prod_eq_two_mul perfect, Finset.prod_pair p5, simple, five, pow_one, pow_one] at components
  have pd' : 3 ∣ 1 + p := by omega
  have supplied := (Nat.mul_dvd_mul pd' (by decide : 3 ∣ 1 + 5)).trans components
  have nine : 3 ^ 2 ∣ n := by
    apply (by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left
    exact supplied
  have two := (Nat.prime_three.pow_dvd_iff_le_factorization perfect.2.ne').mp nine
  omega

theorem excludes_eleven_twelve_fifteen {n k : ℕ} {S : Finset ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (floor : ∀ r ∈ S, 25000 ≤ r) (h3 : 3 ∣ n) (h5 : 5 ∣ n)
    (seed : 65537 ∈ S) (depth : padicValNat 2 (n.factorization 65537) = k)
    (high : ∀ r ∈ S, r ∣ 65537 ^ (2 ^ k) + 1 → 2 ^ (k + 16) ∣ r - 1) :
    k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 15 := by
  have f3 := simple_outside perfect repeated Nat.prime_three (by decide) h3
    (fun mem => by have := floor 3 mem; omega)
  have f5 := simple_outside perfect repeated (by norm_num : Nat.Prime 5) (by decide) h5
    (fun mem => by have := floor 5 mem; omega)
  have ban {d p : ℕ} (equality : k = d) (root : LowPrime d p) (p5 : p ≠ 5)
      (res : p % 3 = 2) : False := by
    have fixed := depth.trans equality
    have high' : ∀ r ∈ S, r ∣ 65537 ^ (2 ^ d) + 1 → 2 ^ (d + 16) ∣ r - 1 := by
      simpa only [← equality] using high
    obtain ⟨pd, simple⟩ := low_simple perfect repeated seed fixed high' root
    exact (no_simple_two_mod_three perfect f3 f5 h5 root.1 pd p5 simple) res
  exact ⟨fun e => ban e root_at_11 (by decide) (by decide),
    fun e => ban e root_at_12 (by decide) (by decide),
    fun e => ban e root_at_15 (by decide) (by decide)⟩

theorem depth_ten_requires_even_170557441 {n : ℕ} {S : Finset ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (small : ∀ r, r.Prime → r ∣ n → r < 5057 → AllowedSmall r)
    (seed : 65537 ∈ S) (depth : padicValNat 2 (n.factorization 65537) = 10)
    (high : ∀ r ∈ S, r ∣ 65537 ^ (2 ^ 10) + 1 → 2 ^ (10 + 16) ∣ r - 1) :
    170557441 ∈ S ∧ Even (n.factorization 170557441) := by
  obtain ⟨pd, ps⟩ := low_simple perfect repeated seed depth high root_at_10
  have qp := prime_170557441
  have qn := successor perfect root_at_10.1 pd qp (by decide) (by rw [ps, pow_one]; decide)
  have e : Even (n.factorization 170557441) := by
    rcases Nat.even_or_odd (n.factorization 170557441) with even | odd
    · exact even
    have transfer := odd.nat_add_dvd_pow_add_pow 170557441 1
    rw [one_pow] at transfer
    have supply : 11 ∣ 1 + 170557441 ^ n.factorization 170557441 := by
      rw [add_comm 1]
      exact (by decide : 11 ∣ 170557441 + 1).trans transfer
    have eleven := successor perfect qp qn (by norm_num : Nat.Prime 11) (by decide) supply
    exact False.elim ((by simp [AllowedSmall] : ¬ AllowedSmall 11)
      (small 11 (by norm_num) eleven (by decide)))
  have pos := qp.factorization_pos_of_dvd perfect.2.ne' qn
  obtain ⟨j, hj⟩ := e
  have square := (qp.pow_dvd_iff_le_factorization perfect.2.ne').mpr
    (show 2 ≤ n.factorization 170557441 by omega)
  exact ⟨(repeated _).mpr ⟨qp, by decide, square⟩, ⟨j,hj⟩⟩

end Erdos1052ThinDepth

/- The forced repeated successor at depth ten needs another odd donor. -/
namespace Erdos1052ThinDepth

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)
open Erdos1052RepeatedValuation (exponent_sum_of_balance)

theorem binary_does_not_supply_170557441 {a : ℕ} (a16 : a % 32 = 16) :
    ¬ 170557441 ∣ 2 ^ a + 1 := by
  let x : ZMod 170557441 := 2 ^ 5205
  have minus : x ^ (2 ^ 13) = -1 := by
    dsimp [x]
    rw [← pow_mul]
    change (2 : ZMod 170557441) ^ 42639360 = -1
    reduce_mod_char
  have unequal : (-1 : ZMod 170557441) ≠ 1 := by decide
  have order : orderOf x = 2 ^ (13 + 1) :=
    orderOf_eq_prime_pow (p:=2) (n:=13) (minus ▸ unequal) (by
      rw [pow_succ, pow_mul, minus]
      norm_num)
  intro d
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr d
  push_cast at zero
  have neg : (2 : ZMod 170557441) ^ a = -1 := eq_neg_of_add_eq_zero_left zero
  have squared : (2 : ZMod 170557441) ^ (2*a) = 1 := by
    rw [show 2*a = a+a by omega, pow_add, neg]
    norm_num
  have once : x ^ (2*a) = 1 := by
    dsimp [x]
    rw [← pow_mul, mul_comm 5205, pow_mul, squared, one_pow]
  have divides := orderOf_dvd_of_pow_eq_one once
  rw [order] at divides
  have parity := (by decide : 64 ∣ 2 ^ (13 + 1)).trans divides
  omega

private theorem odd_supplier_beyond_one {n q seed : ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n) (prime : q.Prime) (odd : q ≠ 2)
    (two : 2 ≤ n.factorization q) (member : seed ∈ n.primeFactors)
    (seedval : (seed ^ n.factorization seed + 1).factorization q = 1)
    (not_binary : ¬ q ∣ 2 ^ n.factorization 2 + 1) :
    ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ seed ∧ q ∣ p ^ n.factorization p + 1 := by
  let val := fun p : ℕ => (p ^ n.factorization p + 1).factorization q
  have v0 : val 2 = 0 := Nat.factorization_eq_zero_of_not_dvd not_binary
  by_contra absent
  have bound (p : ℕ) (pm : p ∈ n.primeFactors) : val p ≤ if p = seed then 1 else 0 := by
    by_cases same : p = seed
    · subst p
      simp [show val seed = 1 from seedval]
    rw [if_neg same]
    by_cases p2 : p = 2
    · subst p
      exact v0.le
    have not_supplier : ¬ q ∣ p ^ n.factorization p + 1 :=
      fun d => absent ⟨p, pm, p2, same, d⟩
    exact (show val p = 0 from Nat.factorization_eq_zero_of_not_dvd not_supplier).le
  have bounded := Finset.sum_le_sum bound
  rw [show (∑ p ∈ n.primeFactors, if p = seed then 1 else 0) = 1 by simp [member]] at bounded
  rw [exponent_sum_of_balance perfect.2.ne' prime odd (prod_eq_two_mul perfect)] at two
  change 2 ≤ ∑ p ∈ n.primeFactors, val p at two
  omega

private theorem twice_prime_valuation {q : ℕ} (prime : q.Prime) (odd : q ≠ 2) :
    (2 * q).factorization q = 1 := by
  have not_two : ¬ q ∣ 2 :=
    fun d => odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d)
  rw [Nat.factorization_mul (by decide : 2 ≠ 0) prime.ne_zero, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd not_two, prime.factorization_self, zero_add]

theorem depth_ten_needs_another_odd_supplier {n : ℕ} {S : Finset ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (small : ∀ p, p.Prime → p ∣ n → p < 5057 → AllowedSmall p)
    (seed : 65537 ∈ S) (a16 : padicValNat 2 n % 32 = 16)
    (depth : padicValNat 2 (n.factorization 65537) = 10)
    (high : ∀ r ∈ S, r ∣ 65537 ^ (2 ^ 10) + 1 → 2 ^ (10 + 16) ∣ r - 1) :
    ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 341114881 ∧
      170557441 ∣ p ^ n.factorization p + 1 := by
  have qp := prime_170557441
  have qo : (170557441 : ℕ) ≠ 2 := by decide
  obtain ⟨repeats,_⟩ := depth_ten_requires_even_170557441 perfect repeated small seed depth high
  have two := (qp.pow_dvd_iff_le_factorization perfect.2.ne').mp ((repeated _).mp repeats).2.2
  obtain ⟨pd,ps⟩ := low_simple perfect repeated seed depth high root_at_10
  have m0 := Nat.mem_primeFactors.mpr ⟨root_at_10.1, pd, perfect.2.ne'⟩
  apply odd_supplier_beyond_one perfect qp qo two m0
  · rw [ps, pow_one, show 341114881 + 1 = 2 * 170557441 by decide]
    exact twice_prime_valuation qp qo
  · rw [Nat.factorization_def n Nat.prime_two]
    exact binary_does_not_supply_170557441 a16

end Erdos1052ThinDepth

#print axioms Erdos1052ThinDepth.root_at_10
#print axioms Erdos1052ThinDepth.root_at_11
#print axioms Erdos1052ThinDepth.root_at_12
#print axioms Erdos1052ThinDepth.root_at_15
#print axioms Erdos1052ThinDepth.prime_170557441
#print axioms Erdos1052ThinDepth.excludes_eleven_twelve_fifteen
#print axioms Erdos1052ThinDepth.depth_ten_requires_even_170557441
#print axioms Erdos1052ThinDepth.binary_does_not_supply_170557441
#print axioms Erdos1052ThinDepth.depth_ten_needs_another_odd_supplier
