import SuccessorCertificates
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1

/-! Add the disjoint successor primes to the repeated support in the registered 17-adic branch. -/

namespace Erdos1052ThirdPrimeSuccessors

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (cop2 dvd_two_mul_of_src fact2_eq fact_pos)

private theorem repeat_source {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hq : q ∈ S) : q ∈ n.primeFactors := by
  have data := (hS q).mp hq
  exact data.1.mem_primeFactors ((dvd_pow_self q (by decide : (2:ℕ) ≠ 0)).trans data.2.2) hn.2.ne'

private theorem forced_repeat {n q p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (parity : ∀ p ∈ n.primeFactors, p%3=2 → n.factorization p%2=0)
    (source : q ∈ n.primeFactors) (prime : p.Prime) (odd : p ≠ 2) (mod3 : p%3=2)
    (hd : p ∣ 1 + q^n.factorization q) : p ∈ S := by
  have mem := prime.mem_primeFactors
    ((cop2 prime odd).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn source hd)) hn.2.ne'
  have pos := fact_pos mem
  have even := parity p mem mod3
  exact (hS p).mpr ⟨prime, odd, (prime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩

/-- Keep the original seed set itself, so primes outside it can be counted separately.
The seed construction and lifting are from the merged reduction by Pixelstorm44. -/
theorem tower_repeats {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (parity : ∀ p ∈ n.primeFactors, p%3=2 → n.factorization p%2=0)
    (ha : padicValNat 2 n%8=4) :
    let j := padicValNat 17 (padicValNat 2 n)
    ∃ U : Finset ℕ, U.card = j+1 ∧
      ∀ p ∈ U, p ∈ S ∧ p%3=2 ∧ p ∣ (16:ℕ)^(17^j)+1 := by
  intro j
  obtain ⟨U, size, primes⟩ := Erdos1052SeedAmplification.seed_has_distinct_primes
    (x:=16) (p:=17) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) j
  have h17 : 17^j ∣ padicValNat 2 n := pow_padicValNat_dvd
  have h4 : 4 ∣ padicValNat 2 n := by omega
  obtain ⟨m, hm⟩ := ((by decide : Nat.Coprime 4 17).pow_right j).mul_dvd_of_dvd_of_dvd h4 h17
  have odd : Odd m := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨t, ht⟩
    have h8 : 8 ∣ padicValNat 2 n := ⟨17^j*t, by rw [hm,ht]; ring⟩
    omega
  have lift := odd.nat_add_dvd_pow_add_pow (16^(17^j) : ℕ) 1
  have eqn : ((16:ℕ)^(17^j))^m = 2^(padicValNat 2 n) := by
    rw [show (16:ℕ)=2^4 by decide, ← pow_mul, ← pow_mul, ← mul_assoc, ← hm]
  rw [one_pow, eqn] at lift
  have two_mem := Nat.prime_two.mem_primeFactors (two_dvd_of_isUnitaryPerfect hn) hn.2.ne'
  refine ⟨U, size, fun p hp => ?_⟩
  obtain ⟨prime, mod3, div⟩ := primes p hp
  have odd_prime : p ≠ 2 := by
    intro equal
    have odd : Odd ((16:ℕ)^(17^j)+1) :=
      ((by decide : Even (16:ℕ)).pow_of_ne_zero (by positivity)).add_one
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (equal ▸ div))
  have included : p ∈ S := forced_repeat hn hS parity two_mem prime odd_prime mod3
    (by simpa only [fact2_eq, Nat.add_comm 1] using div.trans lift)
  exact ⟨included,mod3,div⟩

private theorem certified_repeats {n q d : ℕ} {S V : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (parity : ∀ p ∈ n.primeFactors, p%3=2 → n.factorization p%2=0)
    (source : q ∈ n.primeFactors) (residue : n.factorization q % (2*d) = d)
    (cases : ∀ p ∈ V, p.Prime ∧ p ≠ 2 ∧ p%3=2 ∧ avoidsTower p ∧
      npowBinRec d (q : ZMod p) = -1) :
    ∀ p ∈ V, p ∈ S ∧ p%3=2 ∧ ∀ j : ℕ, ¬p ∣ (16:ℕ)^(17^j)+1 := by
  intro p hp
  obtain ⟨prime,odd,mod3,cert,seed⟩ := cases p hp
  exact ⟨forced_repeat hn hS parity source prime odd mod3 (successor_dvd_of_residue seed residue),
    mod3, fun _ => no_tower_member prime odd cert⟩

theorem tower_with_successors {n : ℕ} {S V : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (parity : ∀ p ∈ n.primeFactors, p%3=2 → n.factorization p%2=0)
    (ha : padicValNat 2 n%8=4) (third : 2879347902817 ∈ S)
    (extras : ∀ p ∈ V, p ∈ S ∧ p%3=2 ∧ ∀ j : ℕ, ¬p ∣ (16:ℕ)^(17^j)+1) :
    padicValNat 17 (padicValNat 2 n) + V.card + 2 ≤ S.card := by
  obtain ⟨U, size, seeded⟩ := tower_repeats hn hS parity ha
  have none : Disjoint U V := Finset.disjoint_left.mpr fun p hu hv =>
    (extras p hv).2.2 _ (seeded p hu).2.2
  have outside : 2879347902817 ∉ U ∪ V := by
    intro h
    have mod3 : (2879347902817:ℕ)%3=2 := (Finset.mem_union.mp h).elim
      (fun hu => (seeded _ hu).2.1) (fun hv => (extras _ hv).2.1)
    exact (by decide : (2879347902817:ℕ)%3 ≠ 2) mod3
  have sub : insert 2879347902817 (U ∪ V) ⊆ S := by
    apply Finset.insert_subset third
    exact Finset.union_subset (fun p hp => (seeded p hp).1) (fun p hp => (extras p hp).1)
  have bound := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem outside, Finset.card_union_of_disjoint none, size] at bound
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem stronger_support_bounds {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (parity : ∀ p ∈ n.primeFactors, p%3=2 → n.factorization p%2=0)
    (ha : padicValNat 2 n%8=4) (third : 2879347902817 ∈ S)
    (h17 : 17 ∈ S) (hq : 354689^2 ∣ n) :
    let j := padicValNat 17 (padicValNat 2 n)
    let C := n.factorization 17 % (2*25708463418) = 25708463418
    let D := n.factorization 354689 % (2*239945658568) = 239945658568
    (C → j+10 ≤ S.card) ∧ (D → j+10 ≤ S.card) ∧ (C → D → j+18 ≤ S.card) ∧
      (n.factorization 2879347902817%(2*64)=64 → j+4 ≤ S.card) := by
  intro j C D
  have large : 354689 ∈ S := (hS _).mpr ⟨by norm_num, by decide, hq⟩
  have from17 (h : C) := certified_repeats (d := 25708463418) (V := seventeenSuccessors)
    hn hS parity (repeat_source hn hS h17) h seventeen_facts
  have fromLarge (h : D) := certified_repeats (d := 239945658568) (V := largeSuccessors)
    hn hS parity (repeat_source hn hS large) h large_facts
  have card17 : seventeenSuccessors.card = 8 := by decide +kernel
  have cardLarge : largeSuccessors.card = 8 := by decide +kernel
  have cardJoint : (seventeenSuccessors ∪ largeSuccessors).card = 16 := by decide +kernel
  have cardThird : thirdSixSuccessors.card = 2 := by decide +kernel
  refine ⟨fun h => ?_, fun h => ?_, fun c d => ?_, fun h => ?_⟩
  · simpa only [card17] using tower_with_successors hn hS parity ha third (from17 h)
  · simpa only [cardLarge] using tower_with_successors hn hS parity ha third (fromLarge h)
  · have data (p : ℕ) (hp : p ∈ seventeenSuccessors ∪ largeSuccessors) :=
      (Finset.mem_union.mp hp).elim (from17 c p) (fromLarge d p)
    simpa only [cardJoint] using tower_with_successors hn hS parity ha third data
  · have data := certified_repeats (q := 2879347902817) (d := 64) (V := thirdSixSuccessors)
      hn hS parity (repeat_source hn hS third) h third_six_facts
    simpa only [cardThird] using tower_with_successors hn hS parity ha third data

end Erdos1052ThirdPrimeSuccessors

#print axioms Erdos1052ThirdPrimeSuccessors.tower_repeats
#print axioms Erdos1052ThirdPrimeSuccessors.tower_with_successors
#print axioms Erdos1052ThirdPrimeSuccessors.stronger_support_bounds
