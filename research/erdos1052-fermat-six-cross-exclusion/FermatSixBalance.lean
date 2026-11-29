import CrossExclusion
import Erdos1052SeedAmplification

/-! Exact source balances restricted by the known small-prime support. -/

namespace Erdos1052FermatSix

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

/-- The support permitted below 20699 by the registered hypothesis. -/
def smallPrimes : Finset ℕ := {2,3,5,7,19,31,223,607,3967,7933}

def SmallSupport (n : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → r ∣ n → r < 20699 → r ∈ smallPrimes

def successor (n r : ℕ) : ℕ := r^n.factorization r+1

def OutsideIntake (n p : ℕ) : ℕ :=
  ∑ r ∈ ((n.primeFactors.erase 2).erase P).erase Q, (successor n r).factorization p

private theorem component_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ r ∈ n.primeFactors, successor n r) = 2*n := by
  simpa only [successor,Nat.add_comm 1] using prod_eq_two_mul hn

private theorem factor_support {n r d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r ∈ n.primeFactors) (hd : d.Prime) (hd2 : d ≠ 2)
    (h : d ∣ successor n r) : d ∣ n := by
  have hProd := h.trans (Finset.dvd_prod_of_mem (successor n) hr)
  rw [component_product hn] at hProd
  exact (hd.dvd_mul.mp hProd).resolve_left (fun hw => hd2 ((Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp hw))

private theorem valuation_balance {n d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hd : d.Prime) (hd2 : d ≠ 2) :
    ∑ r ∈ n.primeFactors, (successor n r).factorization d = n.factorization d := by
  have h := congrArg (fun v : ℕ => v.factorization d) (component_product hn)
  change (∏ r ∈ n.primeFactors, successor n r).factorization d = (2*n).factorization d at h
  have hnonzero (r : ℕ) (_ : r ∈ n.primeFactors) : successor n r ≠ 0 := Nat.succ_ne_zero _
  rw [Nat.factorization_prod_apply hnonzero,
    Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun hh => hd2 ((Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp hh)),
    zero_add] at h
  exact h

/-- Contributions to the single copy of 3 are exhausted by the simple 5. -/
theorem other_residue_two_even {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1) (h5 : n.factorization 5 = 1)
    (hr : r ∈ n.primeFactors) (hr5 : r ≠ 5) (hr3 : r % 3 = 2) :
    Even (n.factorization r) := by
  have h5p : Nat.Prime 5 := by decide
  have h5m : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨h5p,Nat.dvd_of_factorization_pos (by omega : n.factorization 5 ≠ 0),hn.2.ne'⟩
  let v (x : ℕ) := (successor n x).factorization 3
  have hV5 : v 5 = 1 := by
    simpa only [v,successor,h5,pow_one] using
      (show (6:ℕ).factorization 3 = 1 by decide +kernel)
  have hsum : ∑ q ∈ n.primeFactors, v q = 1 := (valuation_balance hn (by decide) (by decide)).trans h3
  rw [← Finset.add_sum_erase _ _ h5m, hV5] at hsum
  have hrE := Finset.mem_erase.mpr ⟨hr5,hr⟩
  have hr0 := Finset.single_le_sum (f:=v) (fun _ _ => Nat.zero_le _) hrE
  by_contra! hnot
  have ho : Odd (n.factorization r) := Nat.not_even_iff_odd.mp hnot
  have hcast : (r : ZMod 3) = -1 := calc
    _ = ((r % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod r 3).symm
    _ = -1 := by rw [hr3]; decide +kernel
  have hz : (r : ZMod 3)^n.factorization r = -1 := by rw [hcast,ho.neg_one_pow]
  have hdiv : 3 ∣ successor n r := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp only [successor,Nat.cast_add,Nat.cast_pow,Nat.cast_one,hz,neg_add_cancel]
  have hpos : 0 < v r := Nat.Prime.factorization_pos_of_dvd (by decide) (Nat.succ_ne_zero _) hdiv
  omega

/-- The two Fermat factors have no direct transfers under the registered
small-prime exclusion. -/
theorem no_cross_supply {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hsmall : SmallSupport n)
    (hP : P ∈ n.primeFactors) (hQ : Q ∈ n.primeFactors) :
    (¬ Q ∣ successor n P) ∧ (¬ P ∣ successor n Q) := by
  constructor
  · intro h
    have hdiv := factor_support hn hP (by norm_num : Nat.Prime 14081) (by decide)
      (Q_in_P_successor_forces_14081 h)
    exact (by decide : 14081 ∉ smallPrimes) (hsmall _ (by norm_num) hdiv (by decide))
  · intro h
    have hdiv := factor_support hn hQ (by norm_num : Nat.Prime 10753) (by decide)
      (P_in_Q_successor_forces_10753 h)
    exact (by decide : 10753 ∉ smallPrimes) (hsmall _ (by norm_num) hdiv (by decide))

private theorem factorization_of_seed {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : Odd m)
    (hbase : (2^64+1).factorization p = 1) :
    (2^(64*m)+1).factorization p = 1+m.factorization p := by
  have hdiv : p ∣ (2:ℕ)^64+1 := Nat.dvd_of_factorization_pos (by omega)
  have hnod : ¬ p ∣ (2:ℕ)^64 := fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hdiv)
  let : Fact p.Prime := ⟨hp⟩
  have hlte := padicValNat.pow_add_pow (x := (2:ℕ)^64) (y := 1)
    (hp.odd_of_ne_two hp2) hdiv hnod hm
  simpa only [one_pow,←pow_mul,←Nat.factorization_def _ hp,hbase] using hlte

private theorem factorization_of_distinct_pair {a b t : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hne : a ≠ b) (he : t = a*b) : t.factorization a = 1 ∧ t.factorization b = 1 := by
  have h1 : ¬ a ∣ b := fun h => hne ((Nat.prime_dvd_prime_iff_eq ha hb).mp h)
  have h2 : ¬ b ∣ a := fun h => hne ((Nat.prime_dvd_prime_iff_eq hb ha).mp h).symm
  have hfac := he.symm ▸ Nat.factorization_mul ha.ne_zero hb.ne_zero
  constructor
  · rw [hfac,Finsupp.add_apply,ha.factorization_self,Nat.factorization_eq_zero_of_not_dvd h1,add_zero]
  · rw [hfac,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd h2,hb.factorization_self,zero_add]

private theorem seed_factorization_pair :
    (2^64+1).factorization P = 1 ∧ (2^64+1).factorization Q = 1 :=
  factorization_of_distinct_pair primeP primeQ (by decide) (by decide +kernel)

private theorem self_no_supply {n p : ℕ} (hp : p.Prime) (hm : p ∈ n.primeFactors) :
    ¬ p ∣ successor n p := by
  have hnode : n.factorization p ≠ 0 := by
    rwa [←Nat.support_factorization,Finsupp.mem_support_iff] at hm
  exact fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow_self p hnode)).mpr h)

private theorem outside_data {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp2 : p ≠ 2) (h2 : 2 ∈ n.primeFactors)
    (hpP : P ∈ n.primeFactors) (hpQ : Q ∈ n.primeFactors)
    (hzeroP : ¬ p ∣ successor n P) (hzeroQ : ¬ p ∣ successor n Q) :
    n.factorization p = (successor n 2).factorization p+OutsideIntake n p := by
  have hledger := valuation_balance hn hp hp2
  have hP2 : P ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by decide,hpP⟩
  have hQ2 : Q ∈ (n.primeFactors.erase 2).erase P := Finset.mem_erase.mpr
    ⟨by decide,Finset.mem_erase.mpr ⟨by decide,hpQ⟩⟩
  rw [←Finset.add_sum_erase _ _ h2,←Finset.add_sum_erase _ _ hP2,←Finset.add_sum_erase _ _ hQ2,
    Nat.factorization_eq_zero_of_not_dvd hzeroP,Nat.factorization_eq_zero_of_not_dvd hzeroQ,zero_add,zero_add] at hledger
  exact hledger.symm

/-- Exact valuations outside both Fermat factors. The odd part of `a` is `m`. -/
theorem bilateral_seed_ledger {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : Odd m) (ha : n.factorization 2 = 64*m) (hsmall : SmallSupport n)
    (hP : P ∈ n.primeFactors) (hQ : Q ∈ n.primeFactors) :
    n.factorization P = 1+m.factorization P+OutsideIntake n P ∧
    n.factorization Q = 1+m.factorization Q+OutsideIntake n Q := by
  have h2 : 2 ∈ n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,ha]
    have := hm.pos
    positivity
  obtain ⟨hQP,hPQ⟩ := no_cross_supply hn hsmall hP hQ
  have hPL := outside_data hn primeP (by decide) h2 hP hQ (self_no_supply primeP hP) hPQ
  have hQL := outside_data hn primeQ (by decide) h2 hP hQ hQP (self_no_supply primeQ hQ)
  unfold successor at hPL hQL
  rw [ha,factorization_of_seed primeP (by decide) hm seed_factorization_pair.1] at hPL
  rw [ha,factorization_of_seed primeQ (by decide) hm seed_factorization_pair.2] at hQL
  exact ⟨hPL,hQL⟩

#print axioms other_residue_two_even
#print axioms no_cross_supply
#print axioms bilateral_seed_ledger

end Erdos1052FermatSix
