import SeedSupport
import LargeIndices

/-! Distinct primitive sources use a finite budget of off-seed valuations. -/

namespace Erdos1052BinaryLayers

open Finset
open scoped Classical

noncomputable def eligibleSources (n B m : ℕ) : Finset ℕ := by
  classical
  exact (seed m).primeFactors.filter (fun p =>
    B<p ∧ p%12=1 ∧ n.factorization p=1 ∧
    ∀ q∈n.primeFactors.erase 2, ¬p∣componentNext n q)

def offSeed (n m : ℕ) : Finset ℕ := n.primeFactors.filter
  (fun r => r≠2 ∧ r%16≠1 ∧ ¬r∣seed m)

private theorem source_capacity {n m p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hm : Odd m)
    (hpN : p∈n.primeFactors) (hv : n.factorization p=1) (h17 : p%32=17) :
    1 ≤ ∑ r∈offSeed n m, (componentNext n p).factorization r := by
  obtain ⟨r,hr,hr2,hrD,hr16,hrSeed⟩ := successor_has_outside_factor hm h17
  have hD : r∣componentNext n p := by
    rw [componentNext,hv,pow_one,Nat.add_comm]
    exact hrD.trans ⟨2,by omega⟩
  have hN := component_support hn hpN hr hr2 hD
  have hT : r∈offSeed n m :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr,hN,hn.2.ne'⟩,hr2,hr16,hrSeed⟩
  have hPos := hr.factorization_pos_of_dvd (by unfold componentNext; positivity) hD
  exact hPos.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hT)

private theorem outside_budget {n m : ℕ} {U : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : Odd m) (hU : U ⊆ n.primeFactors)
    (hs : ∀ p∈U, n.factorization p=1 ∧ p%32=17) :
    U.card ≤ ∑ r∈offSeed n m, n.factorization r := by
  calc
    U.card = ∑ _p∈U, (1:ℕ) := by simp
    _ ≤ ∑ p∈U, ∑ r∈offSeed n m, (componentNext n p).factorization r :=
      sum_le_sum (fun p hP => source_capacity hn hm (hU hP) (hs p hP).1 (hs p hP).2)
    _ ≤ ∑ p∈n.primeFactors, ∑ r∈offSeed n m, (componentNext n p).factorization r :=
      sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => Nat.zero_le _)
    _ = ∑ r∈offSeed n m, n.factorization r := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro r hr
      obtain ⟨hrN,hr2,_,_⟩ := mem_filter.mp hr
      exact valuation_ledger hn (Nat.prime_of_mem_primeFactors hrN) hr2

/-- Every finite set of qualifying indices yields distinct eligible sources.
Their product is bounded below by the product of the least possible
primitive primes. Each source also consumes at least one odd off-seed
valuation, which can be counted across sources even if they share a prime. -/
theorem layer_capacity {n B m : ℕ} {S D : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hm : Odd m) (ha : n.factorization 2=4*m)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hB : ∀ p∈S, p∣seed m → p ≤ B)
    (hNoSimple : ∀ q∈n.primeFactors, n.factorization q=1 → q%3≠2)
    (hD : ∀ d∈D, d∣m ∧ Squarefree d ∧ ∃ ell, ell.Prime ∧ ell∣d ∧ B<ell ∧
      ∀ q : ℕ, q.Prime → q∣d → q ≤ ell) :
    (∏ d∈D, (16*d+1)) ≤ (∏ p∈eligibleSources n B m, p) ∧
    D.card ≤ ∑ r∈offSeed n m, n.factorization r := by
  classical
  let candidate (d p : ℕ) : Prop := p.Prime ∧ p∣seed m ∧ B<p ∧
    p%32=17 ∧ orderOf (16:ZMod p)=2*d ∧ 16*d∣p-1
  have hPick (d : ℕ) : ∃ p : ℕ, d∉D ∨ candidate d p := by
    by_cases hd : d∈D
    · obtain ⟨hdM,hdS,ell,hell,hellD,hellB,hmax⟩ := hD d hd
      obtain ⟨p,hp,hnD,hpB,h17,ho,hfull⟩ := prime_from_large_layer hm hdM hdS
        hell hellD hellB hmax (fun _ => no_large_common_index hn hm ha hS hB)
      exact ⟨p,Or.inr ⟨hp,hnD,hpB,h17,ho,hfull⟩⟩
    · exact ⟨0,Or.inl hd⟩
  choose p hp using hPick
  have hP (d : ℕ) (hd : d∈D) : candidate d (p d) := (hp d).resolve_left (fun h => h hd)
  have hinj : Set.InjOn p (D : Set ℕ) := by
    intro a ha' b hb' he
    have haO := (hP a ha').2.2.2.2.1
    have hbO := (hP b hb').2.2.2.2.1
    rw [he,hbO] at haO
    omega
  let U := D.image p
  have hData (r : ℕ) (hr : r∈U) : r∈eligibleSources n B m ∧ r∈n.primeFactors ∧
      n.factorization r=1 ∧ r%32=17 := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hr
    obtain ⟨hp,hpD,hpB,h17,_,_⟩ := hP d hd
    obtain ⟨hpN,h12,hv,hOdd⟩ := large_seed_data hn hm ha hS hB hNoSimple hp hpB hpD
    have hpS : p d∈(seed m).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp,hpD,by unfold seed; positivity⟩
    exact ⟨mem_filter.mpr ⟨hpS,hpB,h12,hv,hOdd⟩,hpN,hv,h17⟩
  have hPoint (d : ℕ) (hd : d∈D) : 16*d+1 ≤ p d := by
    obtain ⟨hp,_,_,_,_,hfull⟩ := hP d hd
    have hL := Nat.le_of_dvd (by have := hp.two_le; omega : 0<p d-1) hfull
    omega
  constructor
  · calc
      ∏ d∈D, (16*d+1) ≤ ∏ d∈D, p d := Finset.prod_le_prod' (fun d hd => hPoint d hd)
      _ = ∏ r∈U, r := (Finset.prod_image (f:=fun r : ℕ => r) hinj).symm
      _ ≤ ∏ r∈eligibleSources n B m, r :=
        Finset.prod_le_prod_of_subset_of_one_le' (fun r hr => (hData r hr).1)
          (fun r hr _ => (Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1).one_lt.le)
  · have hCap := outside_budget hn hm (fun r hr => (hData r hr).2.1)
      (fun r hr => (hData r hr).2.2)
    rwa [Finset.card_image_of_injOn hinj] at hCap

/-- The two inequalities specialize to the exact filtered product in
the registered branch with binary exponent four modulo eight. -/
theorem registered_layer_capacity {n B : ℕ} {S D : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ha8 : padicValNat 2 n%8=4)
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hB : ∀ p∈S, p∣2^padicValNat 2 n+1 → p ≤ B)
    (hQ : ∃ q∈S, q≠17 ∧ q%3=2 ∧ n.factorization q%2=1 ∧ 5 ≤ n.factorization q ∧
      ∀ q'∈n.primeFactors, q'%3=2 → n.factorization q'%2=1 → q'=q)
    (hD : ∀ d∈D, d∣padicValNat 2 n/4 ∧ Squarefree d ∧ ∃ ell, ell.Prime ∧ ell∣d ∧
      B<ell ∧ ∀ q : ℕ, q.Prime → q∣d → q ≤ ell) :
    (∏ d∈D, (16*d+1)) ≤
      (∏ p∈(2^padicValNat 2 n+1).primeFactors with B<p ∧ p%12=1 ∧ n.factorization p=1 ∧
        (∀ q∈n.primeFactors.erase 2, ¬p∣1+q^n.factorization q),p) ∧
    D.card ≤ ∑ r∈offSeed n (padicValNat 2 n/4), n.factorization r := by
  classical
  obtain ⟨q,_,_,_,_,hqv,huniq⟩ := hQ
  have hNo (p : ℕ) (hpN : p∈n.primeFactors) (hpv : n.factorization p=1) : p%3≠2 := by
    intro hp3
    have hEq := huniq p hpN hp3 (by rw [hpv])
    rw [hEq] at hpv
    omega
  let m := padicValNat 2 n/4
  have hm : Odd m := Nat.odd_iff.mpr (by dsimp only [m]; omega)
  have ha : padicValNat 2 n=4*m := by dsimp only [m]; omega
  have hfact : n.factorization 2=4*m := (Nat.factorization_def _ Nat.prime_two).trans ha
  have hseed : (2:ℕ)^padicValNat 2 n+1=seed m := by
    rw [ha,pow_mul]
    rfl
  have hB' : ∀ p∈S, p∣seed m → p ≤ B := by simpa only [hseed] using hB
  obtain ⟨hProduct,hBudget⟩ := layer_capacity hn hm hfact hs hB' hNo hD
  refine ⟨?_,hBudget⟩
  rw [hseed]
  refine hProduct.trans_eq (Finset.prod_congr ?_ (fun _ _ => rfl))
  ext p
  simp only [eligibleSources,componentNext,Finset.mem_filter,Finset.mem_erase]

/-- The number of qualifying layers is an explicit difference of two powers
of two, obtained by separating subsets containing a large prime. -/
theorem registered_outside_budget {n B : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ha8 : padicValNat 2 n%8=4)
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hB : ∀ p∈S, p∣2^padicValNat 2 n+1 → p ≤ B)
    (hQ : ∃ q∈S, q≠17 ∧ q%3=2 ∧ n.factorization q%2=1 ∧ 5 ≤ n.factorization q ∧
      ∀ q'∈n.primeFactors, q'%3=2 → n.factorization q'%2=1 → q'=q) :
    let m := padicValNat 2 n/4
    2^m.primeFactors.card - 2^(m.primeFactors.filter (· ≤ B)).card ≤
      ∑ r∈offSeed n m, n.factorization r := by
  dsimp only
  rw [←card_largeIndices]
  exact (registered_layer_capacity hn ha8 hs hB hQ
    (D:=largeIndices (padicValNat 2 n/4) B) (fun _ hd => mem_largeIndices hd)).2

#print axioms source_capacity
#print axioms outside_budget
#print axioms layer_capacity
#print axioms registered_layer_capacity
#print axioms registered_outside_budget

end Erdos1052BinaryLayers
