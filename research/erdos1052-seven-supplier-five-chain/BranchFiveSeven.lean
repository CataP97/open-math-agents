import SevenCongruences
import Application
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2

/-! Apply the exact congruences to the source ledger of a unitary perfect number. -/

namespace Erdos1052SevenSources

open Finset
open Erdos1052Source7927 (component)
open Erdos1052Fermat128 (componentValuation)
open private balance from UnitaryBalance
open private component_le saturated from Application

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2
  (odd_mul_pow_add_one dvd_n_of_dvd_component mem_S_of_mod3_eq_two)

private theorem shift_power_divides {a d e : ℕ} (h : e%(2*d)=d) : 1+a^d ∣ 1+a^e := by
  simpa only [Nat.add_comm 1] using (odd_mul_pow_add_one (b:=a) h)

theorem forced_five_successors (e : ℕ) :
    (e%4=2 → 13 ∣ 1+5^e) ∧
    (e%8=4 → 313 ∣ 1+5^e) ∧
    (e%16=8 → 17 ∣ 1+5^e ∧ 11489 ∣ 1+5^e) := by
  refine ⟨?_,?_,?_⟩
  · intro h
    exact (by decide : 13 ∣ 1+5^2).trans (shift_power_divides h)
  · intro h
    exact (by decide : 313 ∣ 1+5^4).trans (shift_power_divides h)
  · intro h
    have hd : 1+5^8 ∣ 1+5^e := shift_power_divides h
    exact ⟨(by decide : 17 ∣ 1+5^8).trans hd, (by decide : 11489 ∣ 1+5^8).trans hd⟩

theorem external_five_ledger {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h5 : 5 ∣ n) (ha : 4 ∣ n.factorization 2) :
    n.factorization 5 = ∑ q ∈ (n.primeFactors.erase 2).erase 5, componentValuation n 5 q := by
  have p5 : Nat.Prime 5 := by decide
  have h2mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have h5mem := Nat.mem_primeFactors.mpr ⟨p5,h5,hn.2.ne'⟩
  have h5erased : 5 ∈ n.primeFactors.erase 2 := mem_erase.mpr ⟨by decide,h5mem⟩
  have hn2 : componentValuation n 5 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (binary_no_five ha)
  have hn5 : componentValuation n 5 5 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hval := p5.factorization_pos_of_dvd hn.2.ne' h5
    have hz := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_pow_self 5 hval.ne')] at hz
    norm_num at hz
  have h := balance hn p5 (by decide)
  rw [←sum_erase_add _ _ h2mem,hn2,add_zero,←sum_erase_add _ _ h5erased,hn5,add_zero] at h
  exact h

theorem unique_seven_source {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hno3 : ¬ 3 ∣ n) (h7 : n.factorization 7 = 1) :
    ∃ q ∈ n.primeFactors, 7 ∣ component n q ∧ ¬49 ∣ component n q ∧
      (∀ p ∈ n.primeFactors, 7 ∣ component n p → p = q) ∧
      q ≠ 2 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q%6=1 ∧ n.factorization q%2=1 ∧ n.factorization q%7≠0 ∧
      (n.factorization q=1 →
        (q%42=13 ∧ 13≤q) ∧
        (5 ∣ component n q → q%210=139 ∧ 139≤q) ∧
        (25 ∣ component n q → q%1050=349 ∧ 349≤q)) := by
  have p7 : Nat.Prime 7 := by decide
  have p3 : Nat.Prime 3 := by decide
  have h7ne : (7 : ℕ) ≠ 2 := by decide
  have h := (balance hn p7 h7ne).symm.trans h7
  obtain ⟨q,hq,hqv⟩ : ∃ q ∈ n.primeFactors, 0 < componentValuation n 7 q := by
    by_contra! hz
    have hsum := sum_eq_zero (s := n.primeFactors) (f := componentValuation n 7)
      (fun p hp => Nat.eq_zero_of_le_zero (hz p hp))
    omega
  have hqdiv : 7 ∣ component n q := Nat.dvd_of_factorization_pos hqv.ne'
  have huni (p) (hp : p ∈ n.primeFactors) (hpd : 7 ∣ component n p) : p = q := by
    by_contra hne
    exact saturated hn p7 h7ne h7 hp hq hne hqdiv hpd
  have hq2 : q ≠ 2 := by
    intro he
    subst q
    exact binary_no_seven _ hqdiv
  have hq7 : q ≠ 7 := by
    intro he
    subst q
    have hd : 7 ∣ 8 := by simpa only [component,h7,pow_one] using hqdiv
    exact (by decide : ¬ 7 ∣ 8) hd
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hq49 : ¬49 ∣ component n q := by
    intro hd
    change 7^2 ∣ component n q at hd
    have hzero : component n q ≠ 0 := by unfold component; positivity
    have hv := (p7.pow_dvd_iff_le_factorization hzero).mp hd
    have hle := component_le hn p7 h7ne hq
    change (component n q).factorization 7 ≤ n.factorization 7 at hle
    omega
  have hq7mod : q%7≠0 := by
    intro hz
    have he := (Nat.prime_dvd_prime_iff_eq p7 hqp).mp (Nat.dvd_iff_mod_eq_zero.mpr hz)
    exact hq7 he.symm
  have hc := (exact_seven (e := n.factorization q) hq7mod).mp ⟨hqdiv,hq49⟩
  have hOdd := Nat.odd_iff.mpr hc.1
  have hq3 : q%3=1 := by
    have hne0 : q%3≠0 := fun h => hno3 ((Nat.dvd_iff_mod_eq_zero.mpr h).trans (Nat.dvd_of_mem_primeFactors hq))
    have hne2 : q%3≠2 := by
      intro h
      have hd : 3 ∣ q+1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have hshift : q+1 ∣ component n q := by
        simpa only [component,one_pow,Nat.add_comm 1] using hOdd.nat_add_dvd_pow_add_pow q 1
      exact hno3 (dvd_n_of_dvd_component hn hq p3 (by decide) (hd.trans hshift))
    omega
  have hq6 : q%6=1 := by
    have ho := Nat.odd_iff.mp (hqp.odd_of_ne_two hq2)
    omega
  refine ⟨q,hq,hqdiv,hq49,huni,hq2,by omega,hq7,hq6,hc.1,hc.2.1,?_⟩
  intro hq1
  have hd : 7 ∣ 1+q := by simpa only [component,hq1,pow_one] using hqdiv
  simpa only [component,hq1,pow_one] using shared_simple_bounds hq6 hd

set_option maxHeartbeats 1000000 in
theorem two_repeated_five_chain {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hcard : S.card = 2) (h5 : 5 ∈ S)
    (hz : ∃ z ∈ S, 257 ≤ z ∧ z%3=2)
    (evenResidue : ∀ p ∈ n.primeFactors, p%3=2 → n.factorization p%2=0)
    (hno3 : ¬3 ∣ n) (ha : 4 ∣ n.factorization 2) (h7 : n.factorization 7=1) :
    (∃ q ∈ n.primeFactors, 7 ∣ component n q ∧ n.factorization q=1) ∧
    (n.factorization 5%4=2 → n.factorization 13=1 ∧
      ∀ q ∈ n.primeFactors, 7 ∣ component n q → q=13) ∧
    (n.factorization 5%8=4 →
      n.factorization 313=1 ∧ n.factorization 157=1 ∧ n.factorization 79=1 ∧
      n.factorization 5 = 1 + ∑ q ∈ ((n.primeFactors.erase 2).erase 5).erase 79, componentValuation n 5 q) ∧
    n.factorization 5%16≠8 := by
  obtain ⟨z,hzS,hzlo,hzres⟩ := hz
  have hne : (5 : ℕ) ≠ z := by omega
  have hpair : ({5,z} : Finset ℕ).card = 2 := card_pair hne
  have hsub : ({5,z} : Finset ℕ) ⊆ S := insert_subset h5 (singleton_subset_iff.mpr hzS)
  have hshape : S = {5,z} := (eq_of_subset_of_card_le hsub (by rw [hcard,hpair])).symm
  have qsimple {p} (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hres : p%3=1) :
      n.factorization p=1 := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos := hprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    by_contra hh
    have hps := (hS p).mpr ⟨hprime,hp2,(hprime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    rw [hshape] at hps
    rcases mem_insert.mp hps with rfl | h
    · omega
    · rw [mem_singleton] at h
      subst p
      omega
  have h5d : 5 ∣ n := (dvd_pow_self 5 (by decide : (2 : ℕ) ≠ 0)).trans ((hS 5).mp h5).2.2
  have p5 : Nat.Prime 5 := by decide
  have h5p := Nat.mem_primeFactors.mpr ⟨p5,h5d,hn.2.ne'⟩
  have lift {p q} (hp : p.Prime) (hp2 : p ≠ 2) (hq : q ∈ n.primeFactors)
      (hd : p ∣ component n q) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,dvd_n_of_dvd_component hn hq hp hp2 hd,hn.2.ne'⟩
  obtain ⟨q,hq,hqd,_,_,hq2,_,_,hq6,_,_,_⟩ := unique_seven_source hn hno3 h7
  have hq3 : q%3=1 := by omega
  refine ⟨⟨q,hq,hqd,qsimple hq hq2 hq3⟩,?_,?_,?_⟩
  · intro hre
    have hp13 := lift (by norm_num : Nat.Prime 13) (by decide) h5p
      ((forced_five_successors _).1 hre)
    have he13 := qsimple hp13 (by decide) (by decide)
    have hd13 : 7 ∣ component n 13 := by
      rw [component,he13,pow_one]
      decide
    refine ⟨he13,?_⟩
    intro q hq hd
    by_contra hne'
    exact saturated hn (by decide : Nat.Prime 7) (by decide) h7 hq hp13 hne' hd13 hd
  · intro hre
    have hp313 := lift (by norm_num : Nat.Prime 313) (by decide) h5p
      ((forced_five_successors _).2.1 hre)
    have he313 := qsimple hp313 (by decide) (by decide)
    have h313 : 157 ∣ component n 313 := by rw [component,he313,pow_one]; decide
    have hp157 := lift (by norm_num : Nat.Prime 157) (by decide) hp313 h313
    have he157 := qsimple hp157 (by decide) (by decide)
    have h157 : 79 ∣ component n 157 := by rw [component,he157,pow_one]; decide
    have hp79 := lift (by norm_num : Nat.Prime 79) (by decide) hp157 h157
    have he79 := qsimple hp79 (by decide) (by decide)
    have m79 : 79 ∈ (n.primeFactors.erase 2).erase 5 :=
      mem_erase.mpr ⟨by decide,mem_erase.mpr ⟨by decide,hp79⟩⟩
    have h79val : componentValuation n 5 79 = 1 := by
      rw [componentValuation,he79,pow_one]
      decide +kernel
    have hsum := external_five_ledger hn h5d ha
    rw [←sum_erase_add _ _ m79,h79val,add_comm _ 1] at hsum
    exact ⟨he313,he157,he79,hsum⟩
  · intro hre
    have hp17 := lift (by norm_num : Nat.Prime 17) (by decide) h5p
      ((forced_five_successors _).2.2 hre).1
    have h17S := mem_S_of_mod3_eq_two hn hS evenResidue (by norm_num : Nat.Prime 17)
      (by decide) (by decide) (Nat.dvd_of_mem_primeFactors hp17)
    rw [hshape] at h17S
    simp only [mem_insert,mem_singleton] at h17S
    omega

#print axioms forced_five_successors
#print axioms external_five_ledger
#print axioms unique_seven_source
#print axioms two_repeated_five_chain

end Erdos1052SevenSources
