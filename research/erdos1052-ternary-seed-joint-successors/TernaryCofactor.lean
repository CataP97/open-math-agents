import TernaryRoots
import FastModular

/-! The large composite cofactor contributes at least two distinct primes
under the unitary-perfect branch assumptions. -/

namespace Erdos1052Ternary764

open Finset Erdos1052Binary764 Erdos1052FastModular

set_option exponentiation.threshold 1600
set_option maxRecDepth 22000

def cofactor : ℕ := 404412670118735518547219780930428633350034799343354556607794233357798435755298041975196124955590112121161146347816624863502868206251516045260570476342512906589084946663280279079688749254887878566068047287158500471424547440875566793518463528276772900942560588646175460071034931172242195958462029837647418942425862054941771004517087438708138676407442754042044327601

theorem seed_factorization : ternarySeed=82*cofactor := by decide +kernel

private theorem seed_nonzero : ternarySeed≠0 := by
  exact Nat.succ_ne_zero (3^764)

private theorem cofactor_large : 2<cofactor := by decide +kernel
private theorem cofactor_not_two : ¬2 ∣ cofactor := by decide +kernel
private theorem cofactor_not_forty_one : ¬41 ∣ cofactor := by decide +kernel

private theorem fermat_witness : powMod cofactor 160 2 (cofactor-1) ≠ 1 := by decide +kernel

/-- The composite status is certified by exact binary modular powering. -/
theorem cofactor_composite : ¬cofactor.Prime := by
  intro prime
  let : Fact cofactor.Prime := ⟨prime⟩
  have nz : (2:ZMod cofactor) ≠ 0 := fun z =>
    (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) cofactor_large)
      ((ZMod.natCast_eq_zero_iff 2 cofactor).mp z)
  have f := ZMod.pow_card_sub_one_eq_one nz
  have m := (ZMod.natCast_eq_natCast_iff' (2^(cofactor-1)) 1 cofactor).mp (by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using f)
  have fuel : cofactor-1<256^160 := by decide +kernel
  apply fermat_witness
  rw [powMod_eq _ _ _ _ fuel,m,Nat.mod_eq_of_lt (by exact (by decide : 1<2).trans cofactor_large)]

private theorem cofactor_dvd : cofactor ∣ ternarySeed := ⟨82,seed_factorization.trans (Nat.mul_comm _ _)⟩

private theorem cofactor_prime_in_roots {p : ℕ} (pprime : p.Prime) (div : p ∣ cofactor) :
    p ∈ ternaryRoots := by
  refine Finset.mem_erase.mpr ⟨?_,Nat.mem_primeFactors.mpr ⟨pprime,div.trans cofactor_dvd,?_⟩⟩
  · rintro rfl
    exact cofactor_not_two div
  · exact seed_nonzero

theorem cofactor_squarefree {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (only : RepeatedThree n) (e3 : n.factorization 3=764) : Squarefree cofactor := by
  refine Nat.squarefree_iff_prime_squarefree.mpr fun p prime ds => ?_
  have div := (dvd_mul_right p p).trans ds
  have m := cofactor_prime_in_roots prime div
  have incoming : p*p ∣ ternarySeed := ds.trans cofactor_dvd
  change p*p ∣ 3^764+1 at incoming
  rw [← pow_two] at incoming
  have supplied : Supply n 3 (p^2) := three_supply hn e3 incoming
  exact square_supply_conflict hn only prime (root_prime m).2.1 supplied

/-- A hypothetical solution must contain at least three simple ternary roots. -/
theorem ternary_roots_at_least_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (only : RepeatedThree n) (e3 : n.factorization 3=764) :
    3 ≤ ternaryRoots.card := by
  have nz : cofactor ≠ 0 := (Nat.zero_lt_two.trans cofactor_large).ne'
  have c1 : cofactor ≠ 1 := (Nat.one_lt_two.trans cofactor_large).ne'
  obtain ⟨p,pp,pd⟩ := Nat.ne_one_iff_exists_prime_dvd.mp c1
  have pm := Nat.mem_primeFactors.mpr ⟨pp,pd,nz⟩
  have enough : 2 ≤ cofactor.primeFactors.card := by
    by_contra! small
    have one : cofactor.primeFactors.card=1 := by
      have := Finset.card_pos.mpr ⟨p,pm⟩
      omega
    obtain ⟨q,oneRoot⟩ := Finset.card_eq_one.mp one
    have pq := Nat.prime_of_mem_primeFactors (show q ∈ cofactor.primeFactors by simp [oneRoot])
    have eq := Nat.prod_primeFactors_of_squarefree (cofactor_squarefree hn only e3)
    rw [oneRoot,Finset.prod_singleton] at eq
    exact cofactor_composite (eq ▸ pq)
  have root41 : 41 ∈ ternaryRoots := by
    refine Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,?_,seed_nonzero⟩⟩
    decide +kernel
  have outside : 41 ∉ cofactor.primeFactors := fun h => cofactor_not_forty_one (Nat.dvd_of_mem_primeFactors h)
  have sub : insert 41 cofactor.primeFactors ⊆ ternaryRoots := by
    intro q h
    rcases Finset.mem_insert.mp h with rfl | m
    · exact root41
    · exact cofactor_prime_in_roots (Nat.prime_of_mem_primeFactors m) (Nat.dvd_of_mem_primeFactors m)
  have count := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem outside] at count
  omega

end Erdos1052Ternary764

#print axioms Erdos1052Ternary764.cofactor_composite
#print axioms Erdos1052Ternary764.cofactor_squarefree
#print axioms Erdos1052Ternary764.ternary_roots_at_least_three
