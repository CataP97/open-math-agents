import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum.PowMod

/-! Fixed modular periods and exact single-source contradictions. -/

namespace Erdos1052Fermat764

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

def fermat (t : ℕ) : ℕ := 2^(2^t)+1

structure Branch (n t : ℕ) : Prop where
  unitary : Erdos1052.IsUnitaryPerfect n
  onlyThree : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3
  largeLevel : 13≤t
  binaryExponent : ∃ u : ℕ, Odd u ∧ n.factorization 2=2^t*u

private theorem prime_not_dvd_two {p : ℕ} (hp : p.Prime) (hp2 : p≠2) : ¬p∣2 :=
  fun h => ((Nat.dvd_prime Nat.prime_two).mp h).elim hp.ne_one hp2

private theorem exponent_one {n t p : ℕ} (h : Branch n t) (hp : p∈n.primeFactors)
    (hp2 : p≠2) (hp3 : p≠3) : n.factorization p=1 := by
  have hPrime := Nat.prime_of_mem_primeFactors hp
  have hL := (hPrime.dvd_iff_one_le_factorization h.unitary.2.ne').mp (Nat.dvd_of_mem_primeFactors hp)
  by_contra! hNot
  have hSq := (hPrime.pow_dvd_iff_le_factorization h.unitary.2.ne').mpr (by omega : 2≤n.factorization p)
  exact hp3 ((h.onlyThree p).mp ⟨hPrime,hp2,hSq⟩)

private theorem prime_mem_of_source {n t p q : ℕ} (h : Branch n t) (hp : p.Prime) (hp2 : p≠2)
    (hq : q∈n.primeFactors) (hDiv : p∣1+q^n.factorization q) : p∈n.primeFactors := by
  have hAll := hDiv.trans (dvd_prod_of_mem (fun r => 1+r^n.factorization r) hq)
  rw [prod_eq_two_mul h.unitary] at hAll
  have hPN := ((hp.dvd_mul.mp hAll).resolve_left (prime_not_dvd_two hp hp2))
  exact hp.mem_primeFactors hPN h.unitary.2.ne'

theorem simple_successor {n t p q : ℕ} (h : Branch n t) (hq : q∈n.primeFactors)
    (hq2 : q≠2) (hq3 : q≠3) (hp : p.Prime) (hp2 : p≠2) (hDiv : p∣q+1) :
    p∈n.primeFactors := by
  apply prime_mem_of_source h hp hp2 hq
  rw [exponent_one h hq hq2 hq3,pow_one,add_comm]
  exact hDiv

theorem simple_collision {n t p q r : ℕ} (h : Branch n t) (hq : q∈n.primeFactors)
    (hr : r∈n.primeFactors) (hq2 : q≠2) (hq3 : q≠3) (hr2 : r≠2) (hr3 : r≠3)
    (hqR : q≠r) (hp : p.Prime) (hp2 : p≠2) (hp3 : p≠3)
    (hdq : p∣q+1) (hdr : p∣r+1) : False := by
  let G (x : ℕ) := 1+x^n.factorization x
  have hGq : p∣G q := by simpa [G,exponent_one h hq hq2 hq3,add_comm] using hdq
  have hGr : p∣G r := by simpa [G,exponent_one h hr hr2 hr3,add_comm] using hdr
  have hErased : p ∣ ∏ x ∈ n.primeFactors.erase q, G x :=
    hGr.trans (dvd_prod_of_mem G (mem_erase.mpr ⟨hqR.symm,hr⟩))
  have hSquared : p^2 ∣ ∏ x ∈ n.primeFactors, G x := by
    rw [←prod_erase_mul _ _ hq,pow_two]
    exact Nat.mul_dvd_mul hErased hGq
  change p^2 ∣ ∏ x∈n.primeFactors, (1+x^n.factorization x) at hSquared
  rw [prod_eq_two_mul h.unitary] at hSquared
  have hpCoprime := (hp.coprime_iff_not_dvd.mpr (prime_not_dvd_two hp hp2)).pow_left 2
  exact hp3 ((h.onlyThree p).mp ⟨hp,hp2,hpCoprime.dvd_of_dvd_mul_left hSquared⟩)

theorem fixed_prime_41 {n t : ℕ} (h : Branch n t) (hThree : n.factorization 3%8=4) :
    41∈n.primeFactors := by
  have h3 : 3∈n.primeFactors := Nat.prime_three.mem_primeFactors
    ((Nat.prime_three.dvd_iff_one_le_factorization h.unitary.2.ne').mpr (by omega))
    h.unitary.2.ne'
  have hExp : n.factorization 3=4*(n.factorization 3/4) := by omega
  have hOdd : Odd (n.factorization 3/4) := Nat.odd_iff.mpr (by omega)
  apply prime_mem_of_source h (by decide : (41:ℕ).Prime) (by decide) h3
  rw [hExp,add_comm,pow_mul]
  exact (by decide : 41∣3^4+1).trans (by
    simpa only [one_pow] using hOdd.nat_add_dvd_pow_add_pow (x := (3:ℕ)^4) (y := 1))

theorem fermat_large {t : ℕ} (ht : 13≤t) : 2_000_000 < fermat t := by
  have hExp : 21 ≤ (2:ℕ)^t :=
    (by decide : 21 ≤ (2:ℕ)^13).trans (Nat.pow_le_pow_right (by decide) ht)
  have hPow : (2:ℕ)^21 ≤ 2^(2^t) := Nat.pow_le_pow_right (by decide) hExp
  have hNum : 2_000_000 < (2:ℕ)^21 := by decide
  unfold fermat
  omega

private theorem fermat_mem {n t : ℕ} (h : Branch n t) (hf : (fermat t).Prime) :
    fermat t ∈ n.primeFactors := by
  obtain ⟨u,hu,hExp⟩ := h.binaryExponent
  have hPos : 1≤n.factorization 2 := by
    rw [hExp]
    exact Nat.mul_pos (pow_pos (by decide) _) hu.pos
  have h2 : 2∈n.primeFactors := Nat.prime_two.mem_primeFactors
    ((Nat.prime_two.dvd_iff_one_le_factorization h.unitary.2.ne').mpr hPos) h.unitary.2.ne'
  have hLarge := fermat_large h.largeLevel
  apply prime_mem_of_source h hf (by omega) h2
  rw [hExp,add_comm,pow_mul]
  simpa only [fermat,one_pow] using
    hu.nat_add_dvd_pow_add_pow (x := (2:ℕ)^(2^t)) (y := 1)

/-- A fixed odd divisor of the predecessor exponent gives a reusable period. -/
theorem divisor_of_fermat_successor {period d t p : ℕ}
    (ht : 0<t) (hLevel : period∣t)
    (hPeriod : (2:ℕ)^period ≡ 1 [MOD d])
    (hBase : p∣2^d+1) : p∣fermat t+1 := by
  obtain ⟨v,hv⟩ := hLevel
  have hMod : 2^t ≡ 1 [MOD d] := by
    rw [hv,pow_mul]
    simpa only [one_pow] using hPeriod.pow v
  obtain ⟨k,hk⟩ := hMod.symm.dvd'
  have hEven : 2∣(2:ℕ)^t := dvd_pow_self 2 ht.ne'
  have hOne : 1≤(2:ℕ)^t := Nat.one_le_pow _ _ (by decide)
  have hOddPred : Odd ((2:ℕ)^t-1) := by
    rw [Nat.dvd_iff_mod_eq_zero] at hEven
    exact Nat.odd_iff.mpr (by omega)
  have hkOdd : Odd k := Nat.Odd.of_mul_right (hk ▸ hOddPred)
  have hPow : p∣2^(2^t-1)+1 := hBase.trans (by
    rw [hk,pow_mul]
    simpa only [one_pow] using hkOdd.nat_add_dvd_pow_add_pow (x := (2:ℕ)^d) (y := 1))
  have hIdentity : fermat t+1 = 2*(2^(2^t-1)+1) := by
    unfold fermat
    have hExp : (2:ℕ)^t=(2:ℕ)^t-1+1 := (Nat.sub_add_cancel hOne).symm
    conv_lhs => rw [hExp,pow_succ]
    omega
  rw [hIdentity]
  exact hPow.mul_left 2

theorem first_source {n t p period d : ℕ} (h : Branch n t) (hf : (fermat t).Prime)
    (hLevel : period∣t) (hp : p.Prime) (hp2 : p≠2)
    (hPeriod : (2:ℕ)^period ≡ 1 [MOD d]) (hBase : p∣2^d+1) :
    p∈n.primeFactors := by
  have hLarge := fermat_large h.largeLevel
  exact simple_successor h (fermat_mem h hf) (by omega) (by omega) hp hp2
    (divisor_of_fermat_successor (by have := h.largeLevel; omega) hLevel hPeriod hBase)

#print axioms Erdos1052Fermat764.divisor_of_fermat_successor
#print axioms Erdos1052Fermat764.first_source
#print axioms Erdos1052Fermat764.simple_collision

end Erdos1052Fermat764
