import TwoDescendants
import LargeIndices

/-! In the repeated-17 core, all nontrivial squarefree indices qualify. -/

namespace Erdos1052Repeated17

open Finset Erdos1052BinaryLayers
open private seed_mod_two from SeedSupport
open private factor_of_nonunit_residue from TwoDescendants

/-- The odd part of the binary exponent is coprime to 17 when 11
already occupies the source of the simple prime 3. -/
theorem seventeen_not_dvd_index {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : UniqueSeventeen n) (hm : Odd m) (ha : n.factorization 2=4*m)
    (h3 : 3∣n) (h11 : 11∣n) : ¬17∣m := by
  rintro ⟨k,hk⟩
  have hkO : Odd k := hm.of_dvd_nat ⟨17,by rw [hk,Nat.mul_comm]⟩
  have hDiv : seed 17∣seed m := by
    change (16:ℕ)^17+1 ∣ 16^m+1
    rw [hk,pow_mul]
    simpa only [one_pow] using hkO.nat_add_dvd_pow_add_pow ((16:ℕ)^17) 1
  let w : ℕ := 1021273028302258913
  have hW : w∣seed 17 := ⟨289,by norm_num [w,seed]⟩
  have hW3 : w%3=2 := by decide +kernel
  obtain ⟨p,hp,hpW,hp3⟩ := factor_of_nonunit_residue (k:=3) (by decide : 0<w) (by
    change ¬ w%3=1
    omega)
  have hp3not : p%3≠0 := by
    intro he
    have h := (Nat.dvd_iff_mod_eq_zero.mpr he).trans hpW
    exact (by decide +kernel : ¬3∣w) h
  change p%3≠1 at hp3
  have hp2mod : p%3=2 := by omega
  have hpD := hpW.trans (hW.trans hDiv)
  have hp2 := seed_mod_two hm hp hpD
  have hp17 : p≠17 := by
    intro he
    rw [he] at hpW
    exact (by decide +kernel : ¬17∣w) hpW
  have hp11 : p≠11 := by
    intro he
    have h := seed_prime_mod16 hm hp hpD
    rw [he] at h
    exact (by decide : ¬(16:ℕ)∣11-1) h
  have hpAll := hpD.trans (seed_dvd_n hn hm ha)
  have hpN := Nat.mem_primeFactors.mpr ⟨hp,hpAll,hn.2.ne'⟩
  have h11N : 11∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h11,hn.2.ne'⟩
  have hvp := odd_simple hn hu hp hp2 hp17 hpAll
  have hv3 := odd_simple hn hu Nat.prime_three (by decide) (by decide) h3
  have hv11 := odd_simple hn hu (by decide : Nat.Prime 11) (by decide) (by decide) h11
  have hP3 : 3∣p+1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  exact hp11 (unique_supplier hn Nat.prime_three (by decide) hv3 hpN h11N
    (successor_supply hvp hP3) (successor_supply hv11 (by decide)))

private theorem no_common_index {n m p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : UniqueSeventeen n) (hm : Odd m) (ha : n.factorization 2=4*m)
    (h17 : ¬17∣m) (hp : p.Prime) (hD : p∣m) : ¬p∣seed m := by
  intro hpBin
  have hp2 := seed_mod_two hm hp hpBin
  have hpRepeat := (common_index_gives_square hp hp2 hD hpBin).trans (seed_dvd_n hn hm ha)
  have he := (hu p).mp ⟨hp,hp2,hpRepeat⟩
  exact h17 (he ▸ hD)

theorem every_nontrivial_layer_has_source {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : UniqueSeventeen n) (hm : Odd m) (ha : n.factorization 2=4*m)
    (h3 : 3∣n) (h11 : 11∣n) :
    ∃ U : Finset ℕ, U.card=2^m.primeFactors.card-1 ∧
      ∀ p∈U, p∈n.primeFactors ∧ n.factorization p=1 ∧ p%32=17 ∧ 17<p := by
  classical
  let D := largeIndices m 1
  have h17 := seventeen_not_dvd_index hn hu hm ha h3 h11
  let candidate (d p : ℕ) : Prop := p∈n.primeFactors ∧ n.factorization p=1 ∧ p%32=17 ∧
    17<p ∧ orderOf (16:ZMod p)=2*d
  have pick (d : ℕ) : ∃ p, d∉D ∨ candidate d p := by
    by_cases hd : d∈D
    · obtain ⟨hdM,hdS,ell,hEll,hEllD,hEllB,hMax⟩ := mem_largeIndices hd
      obtain ⟨p,hp,hpD,_,h17mod,hOrd,hFull⟩ := prime_from_large_layer hm hdM hdS
        hEll hEllD hEllB hMax (fun _ hP _ hD => no_common_index hn hu hm ha h17 hP hD)
      have hellD := Nat.le_of_dvd (Nat.pos_of_ne_zero hdS.ne_zero) hEllD
      have hFullL := Nat.le_of_dvd (by have := hp.two_le; omega : 0<p-1) hFull
      have hp17 : 17<p := by omega
      have hpD' := hpD.trans (seed_dvd_n hn hm ha)
      have hpN := Nat.mem_primeFactors.mpr ⟨hp,hpD',hn.2.ne'⟩
      have hpv := odd_simple hn hu hp (by omega) (by omega) hpD'
      exact ⟨p,Or.inr ⟨hpN,hpv,h17mod,hp17,hOrd⟩⟩
    · exact ⟨0,Or.inl hd⟩
  choose p hP using pick
  have valid (d : ℕ) (hd : d∈D) : candidate d (p d) := (hP d).resolve_left (fun h => h hd)
  have hinj : Set.InjOn p (D:Set ℕ) := by
    intro d hd e he h
    have hdO := (valid d hd).2.2.2.2
    have heO := (valid e he).2.2.2.2
    rw [h,heO] at hdO
    omega
  refine ⟨D.image p,?_,?_⟩
  · have hEmpty : m.primeFactors.filter (· ≤ 1) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨hqN,hq1⟩ := mem_filter.mp hq
      exact (Nat.prime_of_mem_primeFactors hqN).one_lt.not_ge hq1
    rw [card_image_of_injOn hinj]
    change (largeIndices m 1).card=_
    rw [card_largeIndices,hEmpty,card_empty,pow_zero]
  · intro r hr
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hr
    obtain ⟨hN,hV,h17,hAbove,_⟩ := valid d hd
    exact ⟨hN,hV,h17,hAbove⟩

#print axioms seventeen_not_dvd_index
#print axioms every_nontrivial_layer_has_source

end Erdos1052Repeated17
