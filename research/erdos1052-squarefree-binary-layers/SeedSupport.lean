import PrimitiveLayers
import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! Local valuations of a unitary perfect number in the bounded-seed branch. -/

namespace Erdos1052BinaryLayers

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open private odd_prime_not_dvd_two from PrimitiveLayers

def componentNext (n r : ℕ) : ℕ := 1+r^n.factorization r

theorem component_support {n q p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q∈n.primeFactors) (hp : p.Prime) (hp2 : p≠2)
    (hD : p∣componentNext n q) : p∣n := by
  have h := hD.trans (dvd_prod_of_mem (componentNext n) hq)
  unfold componentNext at h
  rw [prod_eq_two_mul hn] at h
  exact (hp.dvd_mul.mp h).resolve_left (odd_prime_not_dvd_two hp hp2)

theorem valuation_ledger {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp2 : p≠2) :
    ∑ q ∈ n.primeFactors, (componentNext n q).factorization p = n.factorization p := by
  have hProd : ∏ q ∈ n.primeFactors, componentNext n q = 2*n := prod_eq_two_mul hn
  have h := congrArg (fun y : ℕ => y.factorization p) hProd
  change (∏ q ∈ n.primeFactors, componentNext n q).factorization p = (2*n).factorization p at h
  have hnz (q : ℕ) (_ : q∈n.primeFactors) : componentNext n q ≠ 0 := by unfold componentNext; positivity
  rw [Nat.factorization_prod_apply hnz,Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (odd_prime_not_dvd_two hp hp2),zero_add] at h
  exact h

private theorem binary_support {n m : ℕ} (hm : Odd m) (ha : n.factorization 2=4*m) :
    2∈n.primeFactors := by
  rw [←Nat.support_factorization,Finsupp.mem_support_iff,ha]
  have := hm.pos
  positivity

private theorem binary_identity {n m : ℕ} (ha : n.factorization 2=4*m) :
    componentNext n 2=seed m := by
  unfold componentNext seed
  rw [ha,pow_mul,add_comm]
  rfl

theorem seed_dvd_n {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hm : Odd m)
    (ha : n.factorization 2=4*m) : seed m∣n := by
  have h := dvd_prod_of_mem (componentNext n) (binary_support hm ha)
  rw [binary_identity ha] at h
  unfold componentNext at h
  rw [prod_eq_two_mul hn] at h
  have hOdd : Odd (seed m) := ((by decide : Even (16:ℕ)).pow_of_ne_zero hm.pos.ne').add_one
  exact hOdd.coprime_two_left.symm.dvd_of_dvd_mul_left h

private theorem seed_mod_two {m p : ℕ} (hm : Odd m) (hp : p.Prime) (hD : p∣seed m) : p≠2 := by
  have h := seed_prime_mod16 hm hp hD
  rintro rfl
  exact (by decide : ¬(16:ℕ)∣2-1) h

/-- When a prime in the seed also divides the exponent index, its second
copy already occurs in the seed. -/
theorem common_index_gives_square {m p : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (hIndex : p∣m) (hSeed : p∣seed m) : p^2∣seed m := by
  obtain ⟨e,he⟩ := hIndex
  let x := (16:ℕ)^e
  have hxS : seed m=x^p+1 := by unfold seed; rw [he,Nat.mul_comm p e,pow_mul]
  rw [hxS] at hSeed ⊢
  let : Fact p.Prime := ⟨hp⟩
  have hmod : x^p≡x [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
    push_cast
    exact ZMod.pow_card (x:ZMod p))
  have hx := Nat.modEq_zero_iff_dvd.mp ((hmod.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr hSeed))
  have hNX : ¬p∣x := fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hx)
  have hval := padicValNat.pow_add_pow (hp.odd_of_ne_two hp2) hx hNX (hp.odd_of_ne_two hp2)
  simp only [one_pow,padicValNat_self,←Nat.factorization_def _ hp] at hval
  have hlo : 0<(x+1).factorization p :=
    hp.factorization_pos_of_dvd (show x + 1 ≠ 0 from Nat.succ_ne_zero x) hx
  have htwo : 2≤(x^p+1).factorization p := by omega
  exact (hp.pow_dvd_iff_le_factorization (show x^p + 1 ≠ 0 from Nat.succ_ne_zero (x^p))).mpr htwo

theorem no_large_common_index {n B m : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : Odd m) (ha : n.factorization 2=4*m)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hB : ∀ p∈S, p∣seed m → p ≤ B)
    {p : ℕ} (hp : p.Prime) (hAbove : B<p) (hIndex : p∣m) : ¬p∣seed m := by
  intro hd
  have hp2 := seed_mod_two hm hp hd
  have hs := (common_index_gives_square hp hp2 hIndex hd).trans (seed_dvd_n hn hm ha)
  exact hAbove.not_ge (hB p ((hS p).mpr ⟨hp,hp2,hs⟩) hd)

/-- A seed prime above the threshold is simple, has no odd incoming supply,
and belongs to the residue-one class required by the registered product. -/
theorem large_seed_data {n B m p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : Odd m) (ha : n.factorization 2=4*m)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hB : ∀ p∈S, p∣seed m → p ≤ B)
    (hNoSimple : ∀ q∈n.primeFactors, n.factorization q=1 → q%3≠2)
    (hp : p.Prime) (hAbove : B<p) (hd : p∣seed m) :
    p∈n.primeFactors ∧ p%12=1 ∧ n.factorization p=1 ∧
      ∀ q∈n.primeFactors.erase 2, ¬p∣componentNext n q := by
  have hp2 := seed_mod_two hm hp hd
  have hnD := hd.trans (seed_dvd_n hn hm ha)
  have hpN := Nat.mem_primeFactors.mpr ⟨hp,hnD,hn.2.ne'⟩
  have hNo : ¬p^2∣n := fun h => hAbove.not_ge (hB p ((hS p).mpr ⟨hp,hp2,h⟩) hd)
  have hHi : ¬ 2 ≤ n.factorization p := fun h => hNo ((hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h)
  have hLo := hp.factorization_pos_of_dvd hn.2.ne' hnD
  have hv : n.factorization p=1 := le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hHi)) hLo
  obtain ⟨j,hj⟩ := seed_prime_mod16 hm hp hd
  have hp17 : 17 ≤ p := by have := hp.two_le; omega
  have hp3 : p%3≠0 := by
    intro h
    have h3 : 3∣p := Nat.dvd_iff_mod_eq_zero.mpr h
    have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h3
    omega
  have h3 := hNoSimple p hpN hv
  refine ⟨hpN,by omega,hv,?_⟩
  let val (q : ℕ) := (componentNext n q).factorization p
  have hL : ∑ q∈n.primeFactors, val q=1 := (valuation_ledger hn hp hp2).trans hv
  rw [←Finset.add_sum_erase _ _ (binary_support hm ha)] at hL
  have hBin : 0<val 2 := hp.factorization_pos_of_dvd (by unfold componentNext; positivity)
    (by rwa [binary_identity ha])
  intro q hq hD
  have hPos : 0<val q := hp.factorization_pos_of_dvd (by unfold componentNext; positivity) hD
  have hsum := Finset.single_le_sum (f:=val) (fun _ _ => Nat.zero_le _) hq
  omega

#print axioms valuation_ledger
#print axioms common_index_gives_square
#print axioms no_large_common_index
#print axioms large_seed_data

end Erdos1052BinaryLayers
