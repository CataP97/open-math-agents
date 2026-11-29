import LaterDepthArithmetic
import ReservedSuccessors

/-! Exclude eight depths using a forbidden prime or two suppliers of a small prime. -/
namespace Erdos1052LaterDepth

open Erdos1052WindowSupport
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

def AllowedSmall (q : ℕ) : Prop :=
  q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967

private theorem odd_component_divides {n p q : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (source : p∈n.primeFactors) (odd : Odd q) (supply : q∣component n p) : q∣n := by
  have inclusion := Finset.dvd_prod_of_mem (component n) source
  change component n p ∣ ∏ x∈n.primeFactors, (1+x^n.factorization x) at inclusion
  rw [prod_eq_two_mul perfect] at inclusion
  exact (Nat.coprime_two_right.mpr odd).dvd_of_dvd_mul_left (supply.trans inclusion)

private theorem simple_outside {n p : ℕ} {S : Finset ℕ} (n0 : n≠0)
    (repeated : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (prime : p.Prime) (odd : p≠2) (present : p∣n) (outside : p∉S) :
    n.factorization p=1 := by
  have positive := prime.factorization_pos_of_dvd n0 present
  have notTwo : ¬2≤n.factorization p := fun e =>
    outside ((repeated p).mpr ⟨prime,odd,(prime.pow_dvd_iff_le_factorization n0).mpr e⟩)
  omega

private theorem low_simple {n k p : ℕ} {S : Finset ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (seed : 65537∈S) (depth : padicValNat 2 (n.factorization 65537)=k)
    (high : ∀ r∈S, r∣65537^(2^k)+1 → 2^(k+16)∣r-1)
    (root : LowPrime k p) : p∣n ∧ n.factorization p=1 := by
  obtain ⟨prime,unequal,layer,low⟩ := root
  have n0 := perfect.2.ne'
  have seedFacts := (repeated 65537).mp seed
  have seedDvd := (dvd_pow_self 65537 (by decide : 2≠0)).trans seedFacts.2.2
  have seedMem := Nat.mem_primeFactors.mpr ⟨seedFacts.1,seedDvd,n0⟩
  have positive := seedFacts.1.factorization_pos_of_dvd n0 seedDvd
  have supplies : 65537^(2^k)+1 ∣ component n 65537 := by
    rw [← depth]
    exact low_layer_divides positive.ne'
  have present := odd_component_divides perfect seedMem (prime.odd_of_ne_two unequal)
    (layer.trans supplies)
  exact ⟨present,simple_outside n0 repeated prime unequal present (fun h => low (high p h layer))⟩

private theorem duplicated_successor {n p s q : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (primeP : p.Prime) (primeS : s.Prime) (inP : p∣n) (inS : s∣n) (distinct : p≠s)
    (oneP : n.factorization p=1) (oneS : n.factorization s=1)
    (pSupplies : q∣p+1) (sSupplies : q∣s+1) (qOdd : Odd q) :
    q^2∣n := by
  have pm := Nat.mem_primeFactors.mpr ⟨primeP,inP,perfect.2.ne'⟩
  have sm := Nat.mem_primeFactors.mpr ⟨primeS,inS,perfect.2.ne'⟩
  have ps : ({p} : Finset ℕ) ⊆ n.primeFactors := Finset.singleton_subset_iff.mpr pm
  have ss : ({s} : Finset ℕ) ⊆ n.primeFactors := Finset.singleton_subset_iff.mpr sm
  have disjoint : Disjoint ({p} : Finset ℕ) {s} := by simpa using distinct
  have suppliesP : q∣∏ r∈({p} : Finset ℕ),component n r := by
    simpa [component,oneP,add_comm] using pSupplies
  have suppliesS : q∣∏ r∈({s} : Finset ℕ),component n r := by
    simpa [component,oneS,add_comm] using sSupplies
  simpa only [pow_two] using
    two_batches_divide perfect ps ss disjoint suppliesP suppliesS (qOdd.mul qOdd)

theorem excludes_later_depths {n k : ℕ} {S : Finset ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (floor : ∀ p∈S, 25000≤p)
    (small : ∀ p, p.Prime → p∣n → p<5057 → AllowedSmall p)
    (five : 5∣n) (nineteen : 19∣n)
    (seed : 65537∈S) (depth : padicValNat 2 (n.factorization 65537)=k)
    (high : ∀ p∈S, p∣65537^(2^k)+1 → 2^(k+16)∣p-1) :
    k ∉ ({17,18,20,23,25,28,32,36} : Finset ℕ) := by
  have low {p : ℕ} (root : LowPrime k p) : p∣n ∧ n.factorization p=1 :=
    low_simple perfect repeated seed depth high root
  have forbidden {p q : ℕ} (cert : LowPrime k p ∧ q.Prime ∧ q∣p+1)
      (qOdd : Odd q) (qSmall : q<5057) (no : ¬AllowedSmall q) : False := by
    obtain ⟨inP,one⟩ := low cert.1
    have pm := Nat.mem_primeFactors.mpr ⟨cert.1.1,inP,perfect.2.ne'⟩
    have supplied : q∣component n p := by simpa [component,one,add_comm] using cert.2.2
    exact no (small q cert.2.1 (odd_component_divides perfect pm qOdd supplied) qSmall)
  have duplicate {p s q : ℕ} (cert : LowPrime k p ∧ q.Prime ∧ q∣p+1)
      (primeS : s.Prime) (oddS : s≠2) (inS : s∣n) (smallS : s<25000)
      (distinct : p≠s) (already : q∣s+1) (qOdd : Odd q) (smallQ : q<25000) : False := by
    obtain ⟨inP,oneP⟩ := low cert.1
    have oneS := simple_outside perfect.2.ne' repeated primeS oddS inS
      (fun h => (not_le_of_gt smallS) (floor s h))
    have square := duplicated_successor perfect cert.1.1 primeS inP inS distinct oneP oneS
      cert.2.2 already qOdd
    have oddQ : q≠2 := by
      rintro rfl
      exact (by decide : ¬Odd (2 : ℕ)) qOdd
    exact (not_le_of_gt smallQ) (floor q ((repeated q).mpr ⟨cert.2.1,oddQ,square⟩))
  intro inside
  simp only [Finset.mem_insert,Finset.mem_singleton] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbidden depth_17 (by decide) (by decide) (by simp [AllowedSmall])
  · exact duplicate depth_18 (by norm_num) (by decide) nineteen (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · exact duplicate depth_20 (by norm_num) (by decide) five (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · exact duplicate depth_23 (by norm_num) (by decide) five (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidden depth_25 (by decide) (by decide) (by simp [AllowedSmall])
  · exact duplicate depth_28 (by norm_num) (by decide) nineteen (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidden depth_32 (by decide) (by decide) (by simp [AllowedSmall])
  · exact forbidden depth_36 (by decide) (by decide) (by simp [AllowedSmall])

end Erdos1052LaterDepth

#print axioms Erdos1052LaterDepth.excludes_later_depths
