import OddSuccessors
import RegisteredMass
import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! An odd repeated component at minimal dyadic residue sends a factor outside the binary seed. -/

namespace Erdos1052NonFermat

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

theorem marked_successor_outside_seed {n p : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (hs : 2 ≤ (n.factorization 2).factorization 2) (hp : p ∈ marked n)
    (odd : Odd (n.factorization p))
    (minimal :
      let s := (n.factorization 2).factorization 2
      p ≡ 2^(s+2)+1 [MOD 2^(s+3)]) :
    ∃ r ∈ n.primeFactors, r.Prime ∧ r≠2 ∧
      r ∣ p+1 ∧ r ∣ p^(n.factorization p)+1 ∧ ¬ r ∣ 2^(n.factorization 2)+1 := by
  let a := n.factorization 2
  let s := a.factorization 2
  let k : ℕ := 2^s
  have k4 : 4*k = 2^(s+2) := by dsimp [k]; rw [pow_add]; ring
  have k8 : 8*k = 2^(s+3) := by dsimp [k]; rw [pow_add]; ring
  have pclass : p ≡ 4*k+1 [MOD 8*k] := by simpa only [k4,k8] using minimal
  obtain ⟨r,pr,r2,child,outside⟩ :=
    successor_exits_progression (show 0 < k by dsimp [k]; positivity) pclass
  have lift : p+1 ∣ p^(n.factorization p)+1 := by
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow p 1
  have edge := child.trans lift
  have pMem : p∈n.primeFactors := (mem_filter.mp (mem_filter.mp hp).1).1
  have dv : r ∣ ∏ q∈n.primeFactors, (1+q^(n.factorization q)) :=
    (by simpa only [Nat.add_comm] using edge : r ∣ 1+p^(n.factorization p)).trans
      (dvd_prod_of_mem _ pMem)
  rw [prod_eq_two_mul perfect] at dv
  have rn := (pr.dvd_mul.mp dv).resolve_left (fun h =>
    r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h))
  refine ⟨r,Nat.mem_primeFactors.mpr ⟨pr,rn,perfect.2.ne'⟩,pr,r2,child,edge,?_⟩
  intro root
  have seed : r ∣ 2^(2^s*ordCompl[2] a)+1 := by
    simpa only [s, Nat.ordProj_mul_ordCompl_eq_self] using root
  obtain ⟨d,_,_,hd⟩ := advanced_seed_order hs pr r2 seed
  have relation : 4*k ∣ r-1 := by
    rw [k4]
    exact (dvd_mul_right _ d).trans hd
  exact outside ((Nat.modEq_iff_dvd' pr.one_lt.le).mpr relation).symm

theorem first_layer_exception :
    quotient 1 3 = 13 ∧ Nat.Prime 13 ∧ ¬ (8:ℕ) ∣ 13-1 := by decide +kernel

theorem first_layer_overlap : (5:ℕ) ∣ fermat 1 ∧ (5:ℕ) ∣ quotient 1 5 := by decide +kernel

end Erdos1052NonFermat

#print axioms Erdos1052NonFermat.marked_successor_outside_seed
#print axioms Erdos1052NonFermat.first_layer_exception
#print axioms Erdos1052NonFermat.first_layer_overlap
