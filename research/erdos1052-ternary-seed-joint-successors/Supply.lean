import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib.Tactic

/-! Unit product sources and their finite divisibility conflicts. -/

namespace Erdos1052Binary764

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)

abbrev RepeatedThree (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3

def term (n s : ℕ) : ℕ := 1 + s ^ n.factorization s

def Supply (n s p : ℕ) : Prop := s ∈ n.primeFactors ∧ p ∣ term n s

theorem prime_no_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ∣ 2 :=
  fun h ↦ ((Nat.dvd_prime Nat.prime_two).mp h).elim hp.ne_one hp2

theorem simple_exp {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : RepeatedThree n) (hp : p ∈ n.primeFactors) (hp3 : 3 < p) :
    n.factorization p = 1 := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpos := (hprime.dvd_iff_one_le_factorization hn.2.ne').mp
    (Nat.dvd_of_mem_primeFactors hp)
  by_contra he
  have hsq := (hprime.pow_dvd_iff_le_factorization hn.2.ne').mpr
    (by omega : 2 ≤ n.factorization p)
  have he' := (hrep p).mp ⟨hprime, by omega, hsq⟩
  omega

theorem mem_of_supply {n s p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp3 : 3 < p) (hs : Supply n s p) : p ∈ n.primeFactors := by
  have hD := hs.2.trans (dvd_prod_of_mem (term n) hs.1)
  change p ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) at hD
  rw [prod_eq_two_mul hn] at hD
  exact hp.mem_primeFactors
    ((hp.dvd_mul.mp hD).resolve_left (prime_no_two hp (by omega))) hn.2.ne'

theorem binary_supply {n d p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hd : 0 < d) (hres : n.factorization 2 % (2*d) = d)
    (hdiv : p ∣ 2^d + 1) : Supply n 2 p := by
  have hpos := Nat.mod_le (n.factorization 2) (2*d)
  rw [hres] at hpos
  refine ⟨Nat.prime_two.mem_primeFactors
    ((Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega)) hn.2.ne', ?_⟩
  have hbase : p ∣ 1 + 2 ^ d := by simpa only [add_comm] using hdiv
  exact hbase.trans (one_add_pow_dvd_of_odd_mul hres)

theorem three_supply {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : n.factorization 3 = 764) (hdiv : p ∣ 3^764 + 1) : Supply n 3 p := by
  refine ⟨Nat.prime_three.mem_primeFactors
    ((Nat.prime_three.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega)) hn.2.ne', ?_⟩
  simpa only [term, hthree, add_comm] using hdiv

theorem successor_supply {n s q p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : RepeatedThree n) (hq : q.Prime) (hq3 : 3 < q)
    (hs : Supply n s q) (hd : p ∣ q + 1) : Supply n q p := by
  have hqmem := mem_of_supply hn hq hq3 hs
  exact ⟨hqmem, by simpa only [term, simple_exp hn hrep hqmem hq3, pow_one, add_comm] using hd⟩

private theorem square_impossible {n p : ℕ} (hrep : RepeatedThree n)
    (hp : p.Prime) (hp3 : 3 < p) (hsq : p^2 ∣ 2*n) : False := by
  have hc := (hp.coprime_iff_not_dvd.mpr (prime_no_two hp (by omega))).pow_left 2
  have he := (hrep p).mp ⟨hp, by omega, hc.dvd_of_dvd_mul_left hsq⟩
  omega

theorem square_supply_conflict {n s p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : RepeatedThree n) (hp : p.Prime) (hp3 : 3 < p)
    (hs : Supply n s (p^2)) : False := by
  have hd := hs.2.trans (dvd_prod_of_mem (term n) hs.1)
  change p^2 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) at hd
  rw [prod_eq_two_mul hn] at hd
  exact square_impossible hrep hp hp3 hd

theorem two_supply_conflict {n s t p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : RepeatedThree n) (hp : p.Prime) (hp3 : 3 < p)
    (hne : s ≠ t) (hs : Supply n s p) (ht : Supply n t p) : False := by
  have ht' := ht.2.trans (dvd_prod_of_mem (term n) (mem_erase.mpr ⟨hne.symm, ht.1⟩))
  have hd : p^2 ∣ ∏ q ∈ n.primeFactors, term n q := by
    rw [← prod_erase_mul n.primeFactors (term n) hs.1, pow_two]
    exact Nat.mul_dvd_mul ht' hs.2
  change p^2 ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) at hd
  rw [prod_eq_two_mul hn] at hd
  exact square_impossible hrep hp hp3 hd

theorem root_41 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : n.factorization 3 = 764) : Supply n 3 41 := by
  apply three_supply hn hthree
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
  reduce_mod_char

theorem root_17 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 % 8 = 4) : Supply n 2 17 :=
  binary_supply (d := 4) hn (by decide) ha (by decide)

theorem root_7 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hrep : RepeatedThree n)
    (hthree : n.factorization 3 = 764) : Supply n 41 7 :=
  successor_supply hn hrep (by norm_num) (by norm_num) (root_41 hn hthree) (by decide)

/-- A prime divisor of the odd index `a/4` forces the half-period residue. -/
theorem residue_of_dvd_index {a l : ℕ} (ha : a % 8 = 4) (hdiv : l ∣ a / 4) :
    a % (2 * (4 * l)) = 4 * l := by
  have ha' : a = 4 * (a / 4) := by omega
  have hm : Odd (a / 4) := Nat.odd_iff.mpr (by omega)
  obtain ⟨k, hk⟩ := hdiv
  have hodd : Odd k := (Nat.odd_mul.mp (hk ▸ hm)).2
  rw [ha', hk, ← mul_assoc, mul_comm 2 (4 * l), Nat.mul_mod_mul_left,
    Nat.odd_iff.mp hodd, mul_one]

/-- The mandatory sources 3, 7, 17 and 41 already consume six powers of two. -/
theorem exponent_gt_four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hrep : RepeatedThree n)
    (hthree : n.factorization 3 = 764) (ha : n.factorization 2 % 8 = 4) :
    4 < n.factorization 2 := by
  have h3 := (root_41 hn hthree).1
  have h41 := mem_of_supply hn (by norm_num : Nat.Prime 41) (by decide) (root_41 hn hthree)
  have h17 := mem_of_supply hn (by norm_num : Nat.Prime 17) (by decide) (root_17 hn ha)
  have h7 := mem_of_supply hn (by norm_num : Nat.Prime 7) (by decide) (root_7 hn hrep hthree)
  let T : Finset ℕ := {3, 7, 17, 41}
  have hsub : T ⊆ n.primeFactors := by
    intro p h
    simp only [T, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> assumption
  have heven' : 2 ∣ 1 + 3 ^ 764 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    reduce_mod_char
  have heven : 2 ∣ term n 3 := by
    change 2 ∣ 1 + 3 ^ n.factorization 3
    exact hthree.symm ▸ heven'
  have hprod : ∏ p ∈ T, term n p = term n 3 * (8 * (18 * 42)) := by
    simp [T, term, simple_exp hn hrep h7 (by decide),
      simple_exp hn hrep h17 (by decide), simple_exp hn hrep h41 (by decide)]
  have h64 : 64 ∣ ∏ p ∈ T, term n p := by
    rw [hprod]
    exact Nat.mul_dvd_mul heven (by decide : 32 ∣ 8 * (18 * 42))
  have hbig := h64.trans (Finset.prod_dvd_prod_of_subset T n.primeFactors (term n) hsub)
  change 64 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) at hbig
  rw [prod_eq_two_mul hn] at hbig
  have h32 : 2^5 ∣ n := by
    obtain ⟨k, hk⟩ := hbig
    exact ⟨k, by norm_num; omega⟩
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne').mp h32

#print axioms binary_supply
#print axioms two_supply_conflict
#print axioms residue_of_dvd_index
#print axioms exponent_gt_four

end Erdos1052Binary764
