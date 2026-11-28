import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Algebra.BigOperators.Ring.Nat

/-! Repeated-prime constraints from an arbitrary residue-2 seed prime of Erdős #1052. -/

namespace Erdos1052SeedAmplification

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)

def seed (x p j : ℕ) : ℕ := x ^ (p ^ j) + 1

private theorem seed_ne_zero (x p j : ℕ) : seed x p j ≠ 0 := Nat.succ_ne_zero _

private theorem seed_mod_three {x : ℕ} (hx : x % 3 = 1) (p j : ℕ) : seed x p j % 3 = 2 := by
  unfold seed
  rw [Nat.add_mod, Nat.pow_mod, hx]
  simp

private theorem seed_odd {x p : ℕ} (hx : Even x) (hp : p.Prime) (j : ℕ) :
    Odd (seed x p j) :=
  (hx.pow_of_ne_zero (pow_ne_zero _ hp.ne_zero)).add_one

theorem seed_dvd_next {x p : ℕ} (hp : Odd p) (j : ℕ) : seed x p j ∣ seed x p (j + 1) := by
  unfold seed
  rw [pow_succ p j, pow_mul]
  simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow (x ^ p ^ j) 1 hp

private theorem prime_dvd_all_seeds {x p : ℕ} (hp : Odd p) (hx : p ∣ x + 1) :
    ∀ j, p ∣ seed x p j := by
  intro j
  induction j with
  | zero => simpa [seed] using hx
  | succ j ih => exact ih.trans (seed_dvd_next hp j)

private theorem quotient_val
    {x p j d r : ℕ} (hp : Odd p) (hr : r.Prime) (hr2 : r ≠ 2)
    (hrDvd : r ∣ seed x p j) (hd : seed x p (j + 1) = seed x p j * d) (hd0 : d ≠ 0) :
    padicValNat r d = padicValNat r p := by
  let : Fact r.Prime := ⟨hr⟩
  have hrNot : ¬r ∣ x ^ (p ^ j) := fun h =>
    hr.not_dvd_one ((Nat.dvd_add_iff_right h).mpr (show r ∣ x ^ (p ^ j) + 1 from hrDvd))
  have hlte := padicValNat.pow_add_pow (x := x ^ (p ^ j)) (y := 1)
    (hr.odd_of_ne_two hr2) hrDvd hrNot hp
  simp only [one_pow, ← pow_mul, ← pow_succ] at hlte
  change padicValNat r (seed x p (j + 1)) =
    padicValNat r (seed x p j) + padicValNat r p at hlte
  rw [hd, padicValNat.mul (seed_ne_zero x p j) hd0] at hlte
  exact Nat.add_left_cancel hlte

private theorem primitive_order_dvd
    {x p j q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime)
    (hnew : q ∣ seed x p (j + 1)) (hold : ¬ q ∣ seed x p j) :
    p ^ (j + 1) ∣ q - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have hpodd := hp.odd_of_ne_two hp2
  have hf := (ZMod.natCast_eq_zero_iff _ _).mpr hnew
  have hb : ¬ ((seed x p j : ℕ) : ZMod q) = 0 := fun h =>
    hold ((ZMod.natCast_eq_zero_iff _ _).mp h)
  simp only [seed, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hf hb
  have hF : (-(x : ZMod q)) ^ p ^ (j + 1) = 1 := by
    rw [(hpodd.pow).neg_pow]
    exact neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_left hf)
  have hB : ¬ (-(x : ZMod q)) ^ p ^ j = 1 := by
    rw [(hpodd.pow).neg_pow]
    intro he
    exact hb (by rw [neg_eq_iff_eq_neg.mp he, neg_add_cancel])
  have hnz : -(x : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (pow_ne_zero _ hp.ne_zero)] at hF
    exact zero_ne_one hF
  have ho : orderOf (-(x : ZMod q)) = p ^ (j + 1) := orderOf_eq_prime_pow hB hF
  simpa only [ho] using ZMod.orderOf_dvd_card_sub_one hnz

/-- Every exponent stage contributes a new prime congruent to 2 modulo 3.
The new prime also has a controlled multiplicative order. -/
theorem primitive_prime
    {x p : ℕ} (hx : Even x) (hx3 : x % 3 = 1) (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 2) (hpx : p ∣ x + 1) (j : ℕ) :
    ∃ q, q.Prime ∧ q % 3 = 2 ∧ q ∣ seed x p (j + 1) ∧
      ¬ q ∣ seed x p j ∧ p ^ (j + 1) ∣ q - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hpodd := hp.odd_of_ne_two hp2
  obtain ⟨d, hd⟩ := seed_dvd_next (x := x) hpodd j
  have hd0 : d ≠ 0 := by
    intro h
    exact seed_ne_zero x p (j + 1) (by simpa [h] using hd)
  have hd3 : d % 3 = 1 := by
    have h := congrArg (fun n : ℕ => n % 3) hd
    rw [seed_mod_three hx3, Nat.mul_mod, seed_mod_three hx3] at h
    omega
  have hvd := quotient_val hpodd hp hp2 (prime_dvd_all_seeds hpodd hpx j) hd hd0
  rw [padicValNat_self] at hvd
  obtain ⟨k, hk⟩ := (dvd_iff_padicValNat_ne_zero hd0).mpr (by omega : padicValNat p d ≠ 0)
  have hk3 : k % 3 = 2 := by
    rw [hk, Nat.mul_mod, hp3] at hd3
    omega
  obtain ⟨q, hq, hqk, hq3⟩ := exists_prime_mod3 k hk3
  have hqd : q ∣ d := by rw [hk]; exact dvd_mul_of_dvd_right hqk p
  have hnew : q ∣ seed x p (j + 1) := hd.symm ▸ dvd_mul_of_dvd_right hqd _
  have hq2 : q ≠ 2 := fun h => (Nat.not_even_iff_odd.mpr (seed_odd hx hp (j + 1))) (even_iff_two_dvd.mpr (h ▸ hnew))
  have hqne : q ≠ p := by
    intro he
    subst q
    have hpow : p ^ 2 ∣ d := by
      rw [hk, pow_two]
      exact Nat.mul_dvd_mul_left p hqk
    have := (padicValNat_dvd_iff_le hd0).mp hpow
    omega
  have hold : ¬ q ∣ seed x p j := by
    intro hc
    let : Fact q.Prime := ⟨hq⟩
    have hval := quotient_val hpodd hq hq2 hc hd hd0
    have hval0 : padicValNat q d ≠ 0 := (dvd_iff_padicValNat_ne_zero hd0).mp hqd
    have hqp : q ∣ p := (dvd_iff_padicValNat_ne_zero hp.ne_zero).mpr (hval ▸ hval0)
    exact hqne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp)
  exact ⟨q, hq, hq3, hnew, hold, primitive_order_dvd hp hp2 hq hnew hold⟩

theorem seed_has_distinct_primes
    {x p : ℕ} (hx : Even x) (hx3 : x % 3 = 1) (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 2) (hpx : p ∣ x + 1) (j : ℕ) :
    ∃ U : Finset ℕ, U.card = j + 1 ∧ ∀ q ∈ U, q.Prime ∧ q % 3 = 2 ∧ q ∣ seed x p j := by
  induction j with
  | zero =>
    refine ⟨{p}, by simp, ?_⟩
    intro q hq
    have h : q = p := Finset.mem_singleton.mp hq
    simpa [h, seed] using And.intro hp (And.intro hp3 hpx)
  | succ j ih =>
    obtain ⟨U, hcard, hU⟩ := ih
    obtain ⟨q, hq, hq3, hqNew, hqOld, _⟩ := primitive_prime hx hx3 hp hp2 hp3 hpx j
    have hqU : q ∉ U := fun h => hqOld (hU q h).2.2
    refine ⟨insert q U, by rw [Finset.card_insert_of_notMem hqU, hcard], ?_⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with he | hrU
    · subst r
      exact ⟨hq, hq3, hqNew⟩
    · obtain ⟨hrp, hr3, hrd⟩ := hU r hrU
      exact ⟨hrp, hr3, hrd.trans (seed_dvd_next (hp.odd_of_ne_two hp2) j)⟩

private theorem two_power_seed_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n ≠ 0) : 2 ^ padicValNat 2 n + 1 ∣ n := by
  have h2 := two_dvd_of_isUnitaryPerfect h
  have h2m : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, h.2.ne'⟩
  have hd := (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2m).trans
    (Dvd.intro 1 (by rw [prod_eq_two_mul h, mul_one]))
  rw [Nat.factorization_def n Nat.prime_two, add_comm 1] at hd
  have ho : Odd (2 ^ padicValNat 2 n + 1) :=
    ((by decide : Even (2 : ℕ)).pow_of_ne_zero ha).add_one
  have hc : Nat.Coprime (2 ^ padicValNat 2 n + 1) 2 :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr (fun he => Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr he))).symm
  exact hc.dvd_of_dvd_mul_left hd

/-- Removing copies of the seed prime from the exponent preserves it as a root.
The resulting LTE ladder gives additional distinct seed primes. -/
theorem seed_primes_of_exponent_dvd
    {a p j : ℕ} (ha : 0 < a) (haEven : Even a) (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 2) (hseed : p ∣ 2 ^ a + 1) (hpow : p ^ j ∣ a) :
    ∃ U : Finset ℕ, U.card = j + 1 ∧ ∀ q ∈ U, q.Prime ∧ q % 3 = 2 ∧ q ∣ 2 ^ a + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := hpow
  have hm0 : m ≠ 0 := by
    intro h
    exact ha.ne' (by simp [hm, h])
  have hmEven : Even m := by
    have h := (Nat.even_mul.mp (hm ▸ haEven))
    exact h.resolve_left (Nat.not_even_iff_odd.mpr ((hp.odd_of_ne_two hp2).pow))
  have hx : Even ((2 : ℕ) ^ m) := (by decide : Even (2 : ℕ)).pow_of_ne_zero hm0
  have hx3 : (2 : ℕ) ^ m % 3 = 1 := by
    obtain ⟨u, hu⟩ : 2 ∣ m := even_iff_two_dvd.mp hmEven
    rw [hu, pow_mul, Nat.pow_mod]
    simp
  have hrewrite : ((2 : ℕ)^m)^(p^j) = 2^a := by rw [← pow_mul, mul_comm m, ← hm]
  have hpReduced : p ∣ (2 : ℕ)^m + 1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hseed
    rw [← hrewrite] at hz
    push_cast at hz
    rw [ZMod.pow_card_pow] at hz
    exact (ZMod.natCast_eq_zero_iff _ _).mp (by exact_mod_cast hz)
  obtain ⟨U, hcard, hU⟩ := seed_has_distinct_primes hx hx3 hp hp2 hp3 hpReduced j
  exact ⟨U, hcard, fun q hq => by
    have hh := hU q hq
    simpa [seed, hrewrite] using hh⟩

private theorem two_adic_pos {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : 0 < padicValNat 2 n := by
  rw [← Nat.factorization_def n Nat.prime_two]
  exact Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)

private theorem three_square_of_two_suppliers {n q r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (hr : r ∈ n.primeFactors) (hqr : q ≠ r)
    (hq3 : 3 ∣ 1 + q ^ n.factorization q) (hr3 : 3 ∣ 1 + r ^ n.factorization r) :
    3 ^ 2 ∣ n := by
  let f (p : ℕ) := 1 + p ^ n.factorization p
  have hrErase : r ∈ n.primeFactors.erase q := Finset.mem_erase.mpr ⟨hqr.symm, hr⟩
  have htail : 3 ∣ ∏ p ∈ n.primeFactors.erase q, f p :=
    hr3.trans (Finset.dvd_prod_of_mem f hrErase)
  have hprod : 3 ^ 2 ∣ 2 * n := by
    rw [← prod_eq_two_mul h, ← Finset.mul_prod_erase _ _ hq, pow_two]
    exact Nat.mul_dvd_mul hq3 htail
  exact (by decide : Nat.Coprime (3 ^ 2) 2).dvd_of_dvd_mul_left hprod

private theorem five_exponent_one {n : ℕ} (hn : n ≠ 0) (h5 : 5 ∣ n) (h55 : ¬ 5 ^ 2 ∣ n) :
    n.factorization 5 = 1 := by
  have hfpos := Nat.prime_five.factorization_pos_of_dvd hn h5
  have hfneg := mt ((Nat.prime_five.pow_dvd_iff_le_factorization hn).mpr) h55
  omega

private theorem five_not_seed {a : ℕ} (ha4 : 4 ∣ a) : ¬ 5 ∣ 2 ^ a + 1 := by
  intro h
  obtain ⟨m, hm⟩ := ha4
  have hmod : (2 ^ a + 1) % 5 = 2 := by
    rw [hm, pow_mul, Nat.add_mod, Nat.pow_mod]
    simp
  have := Nat.mod_eq_zero_of_dvd h
  omega

theorem residue_two_seed_prime_is_repeated
    {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha4 : 4 ∣ padicValNat 2 n) (h33 : ¬ 3 ^ 2 ∣ n)
    (h5 : 5 ∣ n) (h55 : ¬ 5 ^ 2 ∣ n)
    (hq : q.Prime) (hq3 : q % 3 = 2) (hseed : q ∣ 2 ^ padicValNat 2 n + 1) :
    q ≠ 2 ∧ q ^ 2 ∣ n := by
  have ha := two_adic_pos h
  have hq2 : q ≠ 2 := by
    intro he
    have hd2 : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self _ ha.ne'
    exact (by decide : ¬ (2 : ℕ) ∣ 1) ((Nat.dvd_add_iff_right hd2).mpr (he ▸ hseed))
  have hq5 : q ≠ 5 := fun he => five_not_seed ha4 (he ▸ hseed)
  have hqn := hseed.trans (two_power_seed_dvd h ha.ne')
  have hqm := Nat.mem_primeFactors.mpr ⟨hq, hqn, h.2.ne'⟩
  have h5m := Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5, h.2.ne'⟩
  have h5exp := five_exponent_one h.2.ne' h5 h55
  have hq1 : n.factorization q ≠ 1 := by
    intro he
    apply h33 (three_square_of_two_suppliers h hqm h5m hq5 ?_ ?_)
    · rw [he, pow_one]
      omega
    · rw [h5exp]
      decide
  have hp := hq.factorization_pos_of_dvd h.2.ne' hqn
  exact ⟨hq2, (hq.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩

/-- For every residue-2 seed prime p, the corresponding valuation of a is
strictly less than the number of residue-2 repeated primes. -/
theorem repeated_count_of_seed_prime_pow
    {n p j : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (ha4 : 4 ∣ padicValNat 2 n) (h33 : ¬ 3 ^ 2 ∣ n)
    (h5 : 5 ∣ n) (h55 : ¬ 5 ^ 2 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2)
    (hseed : p ∣ 2 ^ padicValNat 2 n + 1) (hpow : p ^ j ∣ padicValNat 2 n) :
    j + 1 ≤ (S.filter (fun q => q % 3 = 2)).card := by
  have haEven : Even (padicValNat 2 n) := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans ha4)
  obtain ⟨U, hcard, hU⟩ := seed_primes_of_exponent_dvd (two_adic_pos h) haEven hp hp2 hp3 hseed hpow
  rw [← hcard]
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hqp, hq3, hqd⟩ := hU q hq
  obtain ⟨hq2, hqSq⟩ := residue_two_seed_prime_is_repeated h ha4 h33 h5 h55 hqp hq3 hqd
  exact Finset.mem_filter.mpr ⟨(hS q).mpr ⟨hqp, hq2, hqSq⟩, hq3⟩

theorem large_support_seed_valuation_bound
    {n p : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hlarge : ∀ q ∈ S, 128 ≤ q) (ha4 : 4 ∣ padicValNat 2 n) (h5 : 5 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2) (hseed : p ∣ 2 ^ padicValNat 2 n + 1) :
    padicValNat p (padicValNat 2 n) < (S.filter (fun q => q % 3 = 2)).card := by
  have h33 : ¬ 3 ^ 2 ∣ n := fun hd => by
    have := hlarge 3 ((hS 3).mpr ⟨Nat.prime_three, by decide, hd⟩)
    omega
  have h55 : ¬ 5 ^ 2 ∣ n := fun hd => by
    have := hlarge 5 ((hS 5).mpr ⟨Nat.prime_five, by decide, hd⟩)
    omega
  exact repeated_count_of_seed_prime_pow h hS ha4 h33 h5 h55 hp hp2 hp3 hseed pow_padicValNat_dvd

private theorem component_balance
    {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime) (hp2 : p ≠ 2) :
    n.factorization p =
      (2 ^ padicValNat 2 n + 1).factorization p +
        ∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization p := by
  have h2m := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, h.2.ne'⟩
  have h2p : (2 : ℕ).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))
  calc
    n.factorization p = (2 * n).factorization p := by
      rw [Nat.factorization_mul (by decide) h.2.ne', Finsupp.coe_add, Pi.add_apply, h2p, zero_add]
    _ = _ := by
      rw [← prod_eq_two_mul h, Nat.factorization_prod (fun _ _ => by positivity),
        Finsupp.finsetSum_apply, ← Finset.add_sum_erase _ _ h2m,
        Nat.factorization_def n Nat.prime_two, add_comm 1 (2 ^ padicValNat 2 n)]

theorem unique_seed_prime_not_dvd_exponent
    {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hUnique : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = p)
    (hlarge : 128 ≤ p) (ha4 : 4 ∣ padicValNat 2 n) (h5 : 5 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2) (hseed : p ∣ 2 ^ padicValNat 2 n + 1) :
    ¬ p ∣ padicValNat 2 n := by
  let : Fact p.Prime := ⟨hp⟩
  have hS : ∀ q, q ∈ ({p} : Finset ℕ) ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n := by
    intro q
    simpa only [Finset.mem_singleton] using (hUnique q).symm
  have hL : ∀ q ∈ ({p} : Finset ℕ), 128 ≤ q := fun q hq => (Finset.mem_singleton.mp hq).symm ▸ hlarge
  have hb := large_support_seed_valuation_bound h hS hL ha4 h5 hp hp2 hp3 hseed
  have hfilter : ({p} : Finset ℕ).filter (fun q => q % 3 = 2) = {p} :=
    Finset.filter_eq_self.mpr (fun q hq => (Finset.mem_singleton.mp hq).symm ▸ hp3)
  rw [hfilter, Finset.card_singleton] at hb
  intro hd
  have he := (dvd_iff_padicValNat_ne_zero (two_adic_pos h).ne').mp hd
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- In the surviving single-257 branches the seed supplies one copy of 257.
At least 31 copies come from the odd components, with an odd supplier at
a prime of size at least 4111. -/
theorem single257_supplier_constraints
    {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hUnique : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 257)
    (he : n.factorization 257 % 32 = 0) (ha : padicValNat 2 n % 16 = 8) (h5 : 5 ∣ n) :
    (¬ 257 ∣ padicValNat 2 n) ∧ (2 ^ padicValNat 2 n + 1).factorization 257 = 1 ∧
    31 ≤ (∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 257) ∧
    ∃ q ∈ n.primeFactors, 4111 ≤ q ∧
      Odd ((1 + q ^ n.factorization q).factorization 257) := by
  have hp : Nat.Prime 257 := by norm_num
  let : Fact (Nat.Prime 257) := ⟨hp⟩
  have ha4 : 4 ∣ padicValNat 2 n := ⟨padicValNat 2 n / 4, by omega⟩
  obtain ⟨m, hm⟩ : 8 ∣ padicValNat 2 n := ⟨padicValNat 2 n / 8, by omega⟩
  have hmOdd : Odd m := Nat.odd_iff.mpr (by omega)
  have hpow : 2 ^ padicValNat 2 n = (256 : ℕ)^m := by rw [hm, pow_mul]; norm_num
  have hseed : 257 ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [hpow]
    simpa only [one_pow, show (256 : ℕ) + 1 = 257 by norm_num] using
      Odd.nat_add_dvd_pow_add_pow (256 : ℕ) 1 hmOdd
  have hnot := unique_seed_prime_not_dvd_exponent h hUnique (by decide) ha4 h5
    hp (by decide) (by decide) hseed
  have hmNot : ¬ 257 ∣ m := fun hmD => hnot (hm.symm ▸ dvd_mul_of_dvd_right hmD 8)
  have hVseed : (2 ^ padicValNat 2 n + 1).factorization 257 = 1 := by
    rw [Nat.factorization_def _ hp, hpow]
    have v := padicValNat.pow_add_pow (p := 257) (x := 256) (y := 1)
      (by decide) (by decide) (by decide) hmOdd
    simpa only [one_pow, show (256 : ℕ) + 1 = 257 by norm_num, padicValNat_self,
      padicValNat.eq_zero_of_not_dvd hmNot, add_zero] using v
  have hs := component_balance h hp (by decide)
  rw [hVseed] at hs
  have hExp := (hp.pow_dvd_iff_le_factorization h.2.ne').mp
    (hUnique 257 |>.mpr rfl).2.2
  refine ⟨hnot, hVseed, by omega, ?_⟩
  let f (q : ℕ) := (1 + q ^ n.factorization q).factorization 257
  have hOddSum : Odd (∑ q ∈ n.primeFactors.erase 2, f q) := Nat.odd_iff.mpr (by
    change n.factorization 257 = 1 + ∑ q ∈ n.primeFactors.erase 2, f q at hs
    omega)
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (Odd.pos ((Finset.odd_sum_iff_odd_card_odd f).mp hOddSum))
  obtain ⟨hqE, hqO⟩ := Finset.mem_filter.mp hq
  obtain ⟨hq2, hqF⟩ := Finset.mem_erase.mp hqE
  have hqP := Nat.prime_of_mem_primeFactors hqF
  have hqPos := hqP.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hqF)
  change Odd ((1 + q ^ n.factorization q).factorization 257) at hqO
  have hcomponent : 1 + q ^ n.factorization q ≠ 0 := by omega
  have hqS : 257 ∣ 1 + q ^ n.factorization q :=
    (hp.dvd_iff_one_le_factorization hcomponent).mpr (Odd.pos hqO)
  have hqNot : q ≠ 257 := by
    intro heq
    subst q
    exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self _ hqPos.ne')).mpr hqS)
  have hqe : n.factorization q = 1 := by
    have hnot2 : ¬ 2 ≤ n.factorization q := fun hh =>
      hqNot ((hUnique q).mp ⟨hqP, hq2, (hqP.pow_dvd_iff_le_factorization h.2.ne').mpr hh⟩)
    omega
  rw [hqe, pow_one] at hqS
  have hqSmall : 257 ≤ 1 + q := Nat.le_of_dvd (by omega) hqS
  have hq5 : q ≠ 5 := by omega
  have hq3 : q ≠ 3 := by omega
  have h33 : ¬ 3 ^ 2 ∣ n := fun hd =>
    (by decide : (3 : ℕ) ≠ 257) ((hUnique 3).mp ⟨Nat.prime_three, by decide, hd⟩)
  have h55 : ¬ 5 ^ 2 ∣ n := fun hd =>
    (by decide : (5 : ℕ) ≠ 257) ((hUnique 5).mp ⟨Nat.prime_five, by decide, hd⟩)
  have hq3nz : q % 3 ≠ 0 := fun hz =>
    hq3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqP).mp ((Nat.dvd_iff_mod_eq_zero).mpr hz)).symm)
  have hq3ntwo : q % 3 ≠ 2 := by
    intro ht
    have h5m := Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5, h.2.ne'⟩
    apply h33 (three_square_of_two_suppliers h hqF h5m hq5 ?_ ?_)
    · rw [hqe, pow_one]
      omega
    · rw [five_exponent_one h.2.ne' h5 h55]
      decide
  have hq31 : q % 3 = 1 := by omega
  have hqOdd := Nat.odd_iff.mp (hqP.odd_of_ne_two hq2)
  obtain ⟨k, hk⟩ := hqS
  have hk3 : k % 3 = 1 := by
    have hm := congrArg (fun x : ℕ => x % 3) hk
    rw [Nat.add_mod, hq31, Nat.mul_mod] at hm
    norm_num at hm
    omega
  have hk2 : k % 2 = 0 := by
    have hm := congrArg (fun x : ℕ => x % 2) hk
    rw [Nat.add_mod, hqOdd, Nat.mul_mod] at hm
    norm_num at hm
    omega
  refine ⟨q, hqF, ?_, hqO⟩
  by_contra! hsmall
  have hek : k = 4 ∨ k = 10 := by omega
  rcases hek with rfl | rfl
  · have : q = 1027 := by omega
    subst q
    norm_num at hqP
  · have : q = 2569 := by omega
    subst q
    norm_num at hqP

def modSquare (x m : ℕ) : ℕ → ℕ
  | 0 => x % m
  | j + 1 => (modSquare x m j) ^ 2 % m

private theorem modSquare_eq (x m : ℕ) (j : ℕ) :
    modSquare x m j = x ^ (2 ^ j) % m := by
  induction j with
  | zero => simp [modSquare]
  | succ j ih =>
    rw [modSquare, ih, pow_succ 2 j, pow_mul]
    symm
    exact Nat.pow_mod (x ^ (2 ^ j)) 2 m

private theorem dvd_of_modSquare {x q j : ℕ} (hq : 1 < q)
    (h : modSquare x q j + 1 = q) : q ∣ 1 + x ^ (2 ^ j) := by
  apply Nat.dvd_iff_mod_eq_zero.mpr
  rw [add_comm, Nat.add_mod, ← modSquare_eq, Nat.mod_eq_of_lt hq, h, Nat.mod_self]

private theorem prime_of_257_component
    {n q j : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hUnique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (hq : q.Prime) (hq2 : q ≠ 2) (hmod : modSquare 257 q j + 1 = q)
    (he : n.factorization 257 % 2 ^ (j + 1) = 2 ^ j) :
    q ∣ n := by
  let e := n.factorization 257
  let u := e / 2 ^ (j + 1)
  have hexp : e = 2 ^ j * (2 * u + 1) := by
    calc
      e = e % 2 ^ (j + 1) + 2 ^ (j + 1) * u := (Nat.mod_add_div e _).symm
      _ = _ := by rw [show e % 2 ^ (j + 1) = 2 ^ j from he, pow_succ]; ring
  have hodd : Odd (2 * u + 1) := ⟨u, rfl⟩
  have hqD : q ∣ 1 + (257 : ℕ)^e := by
    have hbase : q ∣ (257 : ℕ) ^ (2^j) + 1 := by
      rw [Nat.add_comm]
      exact dvd_of_modSquare hq.one_lt hmod
    have hl := Odd.nat_add_dvd_pow_add_pow ((257 : ℕ) ^ (2^j)) 1 hodd
    rw [one_pow, ← pow_mul, ← hexp] at hl
    rw [Nat.add_comm]
    exact hbase.trans hl
  have ⟨hp, hp2, hpSq⟩ := (hUnique 257).mpr rfl
  have hpm := Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self 257 two_ne_zero).trans hpSq, h.2.ne'⟩
  have hqBal : q ∣ 2 * n := by
    rw [← prod_eq_two_mul h]
    exact hqD.trans (Finset.dvd_prod_of_mem _ hpm)
  exact (hq.dvd_mul.mp hqBal).resolve_left
    (fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd))

private theorem residue_two_prime_not_dvd
    {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hUnique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) (h5 : 5 ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hq257 : q ≠ 257) (hq3 : q % 3 = 2) :
    ¬ q ∣ n := by
  intro hqn
  have hqF := Nat.mem_primeFactors.mpr ⟨hq, hqn, h.2.ne'⟩
  have hqfPos := hq.factorization_pos_of_dvd h.2.ne' hqn
  have hqf : n.factorization q = 1 := by
    have hnot : ¬ 2 ≤ n.factorization q := fun hc =>
      hq257 ((hUnique q).mp ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization h.2.ne').mpr hc⟩)
    omega
  have h33 : ¬ 3 ^ 2 ∣ n := fun hd =>
    (by decide : (3 : ℕ) ≠ 257) ((hUnique 3).mp ⟨Nat.prime_three, by decide, hd⟩)
  have h55 : ¬ 5 ^ 2 ∣ n := fun hd =>
    (by decide : (5 : ℕ) ≠ 257) ((hUnique 5).mp ⟨Nat.prime_five, by decide, hd⟩)
  have h5F := Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5, h.2.ne'⟩
  apply h33 (three_square_of_two_suppliers h hqF h5F hq5 ?_ ?_)
  · rw [hqf, pow_one]
    omega
  · rw [five_exponent_one h.2.ne' h5 h55]
    decide

private theorem excludes_257_exponent_residue
    {n q j : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hUnique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) (h5 : 5 ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hq257 : q ≠ 257)
    (hq3 : q % 3 = 2) (hmod : modSquare 257 q j + 1 = q) :
    n.factorization 257 % 2 ^ (j + 1) ≠ 2 ^ j := fun he =>
  residue_two_prime_not_dvd h hUnique h5 hq hq2 hq5 hq257 hq3
    (prime_of_257_component h hUnique hq hq2 hmod he)

private theorem excludes_257_level_six
    {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hUnique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) (h5 : 5 ∣ n) :
    n.factorization 257 % 128 ≠ 64 := by
  intro he
  have h769 : Nat.Prime 769 := by norm_num
  have hD : 769 ∣ n := prime_of_257_component (j := 6) h hUnique h769 (by decide) (by decide +kernel) he
  have hm := Nat.mem_primeFactors.mpr ⟨h769, hD, h.2.ne'⟩
  have hp := h769.factorization_pos_of_dvd h.2.ne' hD
  have hn : ¬ 2 ≤ n.factorization 769 := fun hp2 =>
    (by decide : (769 : ℕ) ≠ 257)
      ((hUnique 769).mp ⟨h769, by decide, (h769.pow_dvd_iff_le_factorization h.2.ne').mpr hp2⟩)
  have hsimple : n.factorization 769 = 1 := by omega
  have hsource : 11 ∣ 1 + 769 ^ n.factorization 769 := by rw [hsimple]; decide
  have h11Bal : 11 ∣ 2 * n := by
    rw [← prod_eq_two_mul h]
    exact hsource.trans (Finset.dvd_prod_of_mem _ hm)
  have h11 : 11 ∣ n := (by decide : Nat.Coprime 11 2).dvd_of_dvd_mul_left h11Bal
  exact residue_two_prime_not_dvd h hUnique h5 (by decide : Nat.Prime 11)
    (by decide) (by decide) (by decide) (by decide) h11

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem excluded_257_exponents {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hUnique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) (h5 : 5 ∣ n) :
    n.factorization 257 % 64 ≠ 32 ∧ n.factorization 257 % 128 ≠ 64 ∧
    n.factorization 257 % 256 ≠ 128 ∧ n.factorization 257 % 512 ≠ 256 ∧
    n.factorization 257 % 1024 ≠ 512 := by
  refine ⟨?_, excludes_257_level_six h hUnique h5, ?_, ?_, ?_⟩
  · exact excludes_257_exponent_residue (q := 65537) (j := 5) h hUnique h5
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact excludes_257_exponent_residue (q := 19978241) (j := 7) h hUnique h5
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact excludes_257_exponent_residue (q := 25601) (j := 8) h hUnique h5
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact excludes_257_exponent_residue (q := 40961) (j := 9) h hUnique h5
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem single257_exponent_divisible_by_1024 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hUnique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) (h5 : 5 ∣ n)
    (h32 : n.factorization 257 % 32 = 0) : 1024 ∣ n.factorization 257 := by
  obtain ⟨h64, h128, h256, h512, h1024⟩ := excluded_257_exponents h hUnique h5
  omega

theorem single257_external_supply_at_least_1023 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hUnique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (he : n.factorization 257 % 32 = 0) (ha : padicValNat 2 n % 16 = 8) (h5 : 5 ∣ n) :
    1023 ≤ ∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 257 := by
  have hSeed := (single257_supplier_constraints h hUnique he ha h5).2.1
  have hExp := single257_exponent_divisible_by_1024 h hUnique h5 he
  have hp : Nat.Prime 257 := by norm_num
  have hpos := (hp.pow_dvd_iff_le_factorization h.2.ne').mp ((hUnique 257).mpr rfl).2.2
  have hBal := component_balance h hp (by decide)
  rw [hSeed] at hBal
  omega

#print axioms excluded_257_exponents
#print axioms single257_exponent_divisible_by_1024
#print axioms single257_external_supply_at_least_1023

#print axioms unique_seed_prime_not_dvd_exponent
#print axioms single257_supplier_constraints

#print axioms seed_primes_of_exponent_dvd
#print axioms residue_two_seed_prime_is_repeated
#print axioms large_support_seed_valuation_bound

end Erdos1052SeedAmplification
