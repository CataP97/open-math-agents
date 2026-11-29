import Mathlib

/-! Congruences and certificates for the primitive binary block at exponent eight times a prime. -/

namespace Erdos1052EightPrime

open Finset

theorem binary_dvd_of_zmod {a q : ℕ} (h : (2 : ZMod q) ^ a = -1) :
    q ∣ (2 ^ a + 1) := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, h, neg_add_cancel]

/-- Every root other than 257 occupies the class one modulo 16 times the multiplier prime. -/
theorem primitive_class {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hq257 : q ≠ 257) (hdvd : q ∣ 2 ^ (8 * p) + 1) :
    16 * p ∣ q - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have hpow : (2 : ZMod q) ^ (8 * p) = -1 := by
    have hcast := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
    linear_combination hcast
  have hneg : (-1 : ZMod q) ≠ 1 := by
    intro h
    have ht : ((2 : ℕ) : ZMod q) = 0 := by
      change (2 : ZMod q) = 0
      linear_combination -h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp ht))
  let x : ZMod q := -((2 : ZMod q) ^ 8)
  have hx : x ^ p = 1 := by
    dsimp only [x]
    rw [neg_pow, (hp.odd_of_ne_two hp2).neg_one_pow, ← pow_mul, hpow]
    ring
  have hx1 : x ≠ 1 := by
    intro h
    have ht : ((257 : ℕ) : ZMod q) = 0 := by
      change ((2 ^ 8 + 1 : ℕ) : ZMod q) = 0
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      linear_combination -h
    exact hq257 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 257)).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp ht))
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at hx
    exact zero_ne_one hx
  have hporder : orderOf x = p := orderOf_eq_prime hx hx1
  have hpdiv : p ∣ q - 1 := hporder ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx0)
  let y : ZMod q := (2 : ZMod q) ^ p
  have hy8 : y ^ 8 = -1 := by
    dsimp only [y]
    rw [← pow_mul, Nat.mul_comm p 8, hpow]
  have hy16 : y ^ 16 = 1 := by
    rw [show (16 : ℕ) = 8 * 2 by decide, pow_mul, hy8]
    ring
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : (16 : ℕ) ≠ 0)] at hy16
    exact zero_ne_one hy16
  have hd16 := orderOf_dvd_of_pow_eq_one hy16
  have hnd8 : ¬ orderOf y ∣ 8 := fun hd => hneg (hy8.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hd))
  have htest : ∀ d : Fin 17, d.val ∣ 16 → ¬ d.val ∣ 8 → d.val = 16 := by decide +kernel
  have hyo := htest ⟨orderOf y, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd16)⟩ hd16 hnd8
  have h16 : 16 ∣ q - 1 := hyo ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hy0)
  have hcop : Nat.Coprime 16 p := ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm).pow_left 4
  exact hcop.mul_dvd_of_dvd_of_dvd h16 hpdiv

theorem primitive_lower_bound {p q : ℕ} (hq : q.Prime)
    (hclass : 16 * p ∣ q - 1) : 16 * p + 1 ≤ q := by
  have hq2 := hq.two_le
  have h := Nat.le_of_dvd (by omega : 0 < q - 1) hclass
  omega

theorem primitive_root_has_single_two {p q : ℕ} (hq : q.Prime)
    (hclass : 16 * p ∣ q - 1) : (q + 1).factorization 2 = 1 := by
  obtain ⟨j, hj⟩ := hclass
  rw [Nat.mul_assoc] at hj
  have hsmall : 2 ^ 1 ∣ q + 1 := by
    have := hq.two_le
    norm_num
    omega
  have hbig : ¬ 2 ^ 2 ∣ q + 1 := by
    have := hq.two_le
    norm_num
    omega
  have hlo : 1 ≤ (q + 1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mp hsmall
  have hhi : ¬ 2 ≤ (q + 1).factorization 2 :=
    mt (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mpr hbig
  omega

/-- Successive odd prime divisibility along the normalized supplier graph. -/
inductive PrimePath : ℕ → ℕ → Prop
  | stay (p : ℕ) : PrimePath p p
  | next {p q r : ℕ} (hp : q.Prime) (hn : 3 < q) (hdiv : q ∣ p + 1)
      (rest : PrimePath q r) : PrimePath p r

theorem mem_of_path {S : Finset ℕ} {p r : ℕ}
    (hclosed : ∀ q ∈ S, ∀ s, s.Prime → 3 < s → s ∣ q + 1 → s ∈ S)
    (h : PrimePath p r) (hp : p ∈ S) : r ∈ S := by
  induction h with
  | stay => exact hp
  | next hq hqgt hd _ ih => exact ih (hclosed _ hp _ hq hqgt hd)

def fixedPrimes : Finset ℕ := {7, 11, 17, 43, 67, 83, 257, 331, 661}

/-- A path from a primitive root into the already-supplied fixed primes is an exact obstruction. -/
theorem forbidden_binary_path {p q r C : ℕ} {S : Finset ℕ}
    (hC : C * 257 = 2 ^ (8 * p) + 1)
    (hroot : ∀ q : ℕ, q.Prime → 3 < q → q ∣ C → q ∈ S)
    (hclosed : ∀ q ∈ S, ∀ s, s.Prime → 3 < s → s ∣ q + 1 → s ∈ S)
    (hf : Disjoint S fixedPrimes) (hq : q.Prime) (hgt : 3 < q) (hneq : q ≠ 257)
    (hdiv : q ∣ 2 ^ (8 * p) + 1) (hpath : PrimePath q r) (hr : r ∈ fixedPrimes) : False := by
  rw [← hC, hq.dvd_mul] at hdiv
  have hc : q ∣ C := hdiv.resolve_right (fun h =>
    hneq ((Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 257)).mp h))
  exact Finset.disjoint_left.mp hf (mem_of_path hclosed hpath (hroot q hq hgt hc)) hr

#print axioms binary_dvd_of_zmod
#print axioms primitive_class
#print axioms primitive_lower_bound
#print axioms primitive_root_has_single_two
#print axioms mem_of_path
#print axioms forbidden_binary_path

end Erdos1052EightPrime
