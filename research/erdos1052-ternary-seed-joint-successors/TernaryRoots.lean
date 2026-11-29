import Supply
import Mathlib.FieldTheory.Finite.Basic

/-! A successor of every odd prime divisor of 3^764+1. -/

namespace Erdos1052Ternary764

open Finset Erdos1052Binary764

def ternarySeed : ℕ := 3^764+1

def ternaryRoots : Finset ℕ := ternarySeed.primeFactors.erase 2

theorem root_prime {q : ℕ} (hq : q ∈ ternaryRoots) : q.Prime ∧ 3<q ∧ q ∣ ternarySeed := by
  obtain ⟨q2,mem⟩ := Finset.mem_erase.mp hq
  obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp mem
  have q3 : q ≠ 3 := by
    rintro rfl
    exact (by decide +kernel : ¬3 ∣ ternarySeed) div
  exact ⟨prime,by have := prime.two_le; omega,div⟩

private theorem root_pow {q : ℕ} (d : q ∣ ternarySeed) : (3:ZMod q)^764 = -1 := by
  have z := (ZMod.natCast_eq_zero_iff ternarySeed q).mpr d
  simp only [ternarySeed,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] at z
  exact add_eq_zero_iff_eq_neg.mp z

set_option maxRecDepth 14000 in
private theorem order_options :
    ∀ v : Fin 1529, v.val ∣ 1528 → ¬v.val ∣ 764 → v.val=8 ∨ v.val=1528 := by decide +kernel

/-- The only odd root with order different from 1528 is 41. -/
theorem large_root_period {q : ℕ} (hq : q ∈ ternaryRoots) (other : q ≠ 41) :
    orderOf (3 : ZMod q) = 1528 ∧ 1528 ∣ q-1 := by
  obtain ⟨prime,large,div⟩ := root_prime hq
  let : Fact q.Prime := ⟨prime⟩
  have cop : (3:ZMod q) ≠ 0 := fun hz =>
    (Nat.not_dvd_of_pos_of_lt (by decide : 0<3) large) ((ZMod.natCast_eq_zero_iff 3 q).mp hz)
  have minus := root_pow div
  have ne : (-1:ZMod q) ≠ 1 := by
    intro eq
    have h := congrArg (fun x : ZMod q => x+1) eq
    have two : (2:ZMod q)=0 := by linear_combination -h
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<q))
      ((ZMod.natCast_eq_zero_iff 2 q).mp two)
  have double : (3:ZMod q)^1528=1 := by
    rw [show 1528=764*2 by decide,pow_mul,minus]
    norm_num
  have divides := orderOf_dvd_iff_pow_eq_one.mpr double
  have notHalf : ¬orderOf (3:ZMod q) ∣ 764 := fun hd =>
    ne (minus.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hd))
  have le := Nat.le_of_dvd (by decide : 0<1528) divides
  have choices := order_options ⟨orderOf (3:ZMod q),by omega⟩ divides notHalf
  change orderOf (3:ZMod q)=8 ∨ orderOf (3:ZMod q)=1528 at choices
  rcases choices with eight|full
  · have order8 : (3:ZMod q)^8=1 := eight ▸ pow_orderOf_eq_one (3:ZMod q)
    have sq : ((3:ZMod q)^4)^2=1 := by rw [← pow_mul]; exact order8
    have no : (3:ZMod q)^4 ≠ 1 := by
      intro eq
      have dd := orderOf_dvd_iff_pow_eq_one.mpr eq
      rw [eight] at dd
      exact (by decide : ¬8 ∣ 4) dd
    have neg := (sq_eq_one_iff.mp sq).resolve_left no
    have zero : (((3:ℕ)^4+1 : ℕ) : ZMod q)=0 := by
      simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,neg,neg_add_cancel]
    have dq := (ZMod.natCast_eq_zero_iff _ _).mp zero
    have fac : q ∣ 2*41 := dq
    have d41 := (prime.dvd_mul.mp fac).resolve_left
      (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega))
    exact False.elim (other ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp d41))
  · exact ⟨full,full ▸ ZMod.orderOf_dvd_card_sub_one cop⟩

private theorem order_764 : orderOf (3:ZMod 764)=190 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · decide +kernel
  · intro p prime div
    have pf : p ∣ 2*(5*19) := div
    rcases prime.dvd_mul.mp pf with p2|rest
    · have eq := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp p2
      subst p
      decide +kernel
    · rcases prime.dvd_mul.mp rest with p5|p19
      · have eq := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_five).mp p5
        subst p
        decide +kernel
      · have eq := (Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 19)).mp p19
        subst p
        decide +kernel

set_option exponentiation.threshold 1600 in
private theorem no_pure_candidate {e : ℕ} (pos : 0<e) (cap : e ≤ 764)
    (periodic : 190 ∣ e) : ¬(2*3^e-1) ∣ ternarySeed := by
  have cases : e=190 ∨ e=380 ∨ e=570 ∨ e=760 := by
    have md := Nat.dvd_iff_mod_eq_zero.mp periodic
    omega
  rcases cases with rfl|rfl|rfl|rfl <;> decide +kernel

private theorem two_part_of_root {q : ℕ} (per : 1528 ∣ q-1) (large : 3<q) :
    (q+1).factorization 2=1 := by
  obtain ⟨k,hk⟩ := per
  have both : 2 ∣ q+1 ∧ ¬(2:ℕ)^2 ∣ q+1 := by
    norm_num
    omega
  have low : 0 < (q+1).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero q) both.1
  have high : ¬2 ≤ (q+1).factorization 2 := fun e =>
    both.2 ((Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mpr e)
  exact le_antisymm (Nat.lt_succ_iff.mp (lt_of_not_ge high)) (Nat.succ_le_of_lt low)

/-- Every odd ternary root has a nonternary odd successor, without factoring the cofactor. -/
theorem ternary_has_successor {q : ℕ} (mem : q ∈ ternaryRoots)
    (budget : (q+1).factorization 3 ≤ 764) :
    ∃ r : ℕ, r.Prime ∧ 3<r ∧ r ∣ q+1 := by
  by_cases q41 : q=41
  · subst q
    exact ⟨7,by decide,by decide,by decide⟩
  obtain ⟨_,ql,root⟩ := root_prime mem
  have period := (large_root_period mem q41).2
  have b := two_part_of_root period ql
  by_contra! none
  have sub : (q+1).primeFactors ⊆ ({2,3} : Finset ℕ) := by
    intro r hr
    obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp hr
    have gt := rp.two_le
    have le : r ≤ 3 := by
      by_contra! bad
      exact none r rp bad rd
    have eq : r=2 ∨ r=3 := by omega
    simpa only [Finset.mem_insert,Finset.mem_singleton] using eq
  let e := (q+1).factorization 3
  have form : q+1 = 2*3^e := by
    calc
      q+1 = ∏ r ∈ (q+1).primeFactors, r^(q+1).factorization r :=
        (OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self (Nat.succ_ne_zero q)).symm
      _ = ∏ r ∈ ({2,3} : Finset ℕ), r^(q+1).factorization r := by
        refine Finset.prod_subset sub fun r _ hr => ?_
        have hz : (q+1).factorization r=0 := by
          rw [← Nat.support_factorization,Finsupp.notMem_support_iff] at hr
          exact hr
        rw [hz,pow_zero]
      _ = _ := by rw [Finset.prod_pair (by decide : (2:ℕ) ≠ 3),b,pow_one]
  have ep : 0<e := by
    by_contra! h
    rw [show e=0 by omega,pow_zero,mul_one] at form
    omega
  obtain ⟨u,hu⟩ := period
  have power : 3^e = 764*u+1 := by omega
  have m : 3^e % 764 = 1 := by rw [power,Nat.mul_add_mod]
  have eq : (3:ZMod 764)^e=1 := by
    have eq' := (ZMod.natCast_eq_natCast_iff' (3^e) 1 764).mpr (by simpa using m)
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using eq'
  have divE := orderOf_dvd_iff_pow_eq_one.mpr eq
  rw [order_764] at divE
  have out : q=2*3^e-1 := by omega
  exact no_pure_candidate ep budget divE (out ▸ root)

end Erdos1052Ternary764

#print axioms Erdos1052Ternary764.large_root_period
#print axioms Erdos1052Ternary764.ternary_has_successor
