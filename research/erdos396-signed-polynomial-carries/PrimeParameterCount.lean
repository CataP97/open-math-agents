import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! Distinct primes above the square-root cutoff give disjoint parameter classes. -/

namespace Erdos396SignedCarry

open Finset

def multiplesUpTo (X p : ℕ) : Finset ℕ := (Icc 1 X).filter fun n => p ∣ n

theorem card_multiplesUpTo {p : ℕ} (pos : 0 < p) (X : ℕ) :
    (multiplesUpTo X p).card=X/p := by
  have eq : (range (X/p)).card=(multiplesUpTo X p).card := by
    apply Finset.card_bij (fun k _ => p*(k+1))
    · intro k hk
      have a := Nat.mul_pos pos (Nat.succ_pos k)
      have kbound : k+1 ≤ X/p := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      have upper := (Nat.le_div_iff_mul_le pos).mp kbound
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨a,by simpa [Nat.mul_comm] using upper⟩,
        dvd_mul_right _ _⟩
    · intro i _ j _ equal
      have inv := mul_left_cancel₀ pos.ne' equal
      omega
    · intro n hn
      obtain ⟨hr,m,rfl⟩ := Finset.mem_filter.mp hn
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hr
      have mpos : 0 < m := by
        by_contra! mz
        have : m=0 := by omega
        simp [this] at lo
      have mcap : m ≤ X/p := (Nat.le_div_iff_mul_le pos).mpr (by simpa [Nat.mul_comm] using hi)
      exact ⟨m-1,Finset.mem_range.mpr (by omega),by rw [Nat.sub_add_cancel mpos]⟩
  simpa using eq.symm

def largePrimes (X B : ℕ) : Finset ℕ := (Icc (B+1) X).filter Nat.Prime

theorem large_factor_count {X B : ℕ} (sparse : X < (B+1)^2) :
    ((largePrimes X B).biUnion (multiplesUpTo X)).card =
      ∑ p ∈ largePrimes X B,X/p := by
  have pairwise : (↑(largePrimes X B):Set ℕ).PairwiseDisjoint (multiplesUpTo X) := by
    intro p hp q hq different
    have left := Finset.mem_filter.mp hp
    have right := Finset.mem_filter.mp hq
    apply Finset.disjoint_left.mpr
    intro n hn hm
    obtain ⟨hnrange,hpd⟩ := Finset.mem_filter.mp hn
    have hqd := (Finset.mem_filter.mp hm).2
    have nrange := Finset.mem_Icc.mp hnrange
    have div := ((Nat.coprime_primes left.2 right.2).mpr different).mul_dvd_of_dvd_of_dvd hpd hqd
    have small := Nat.le_of_dvd nrange.1 div
    have l := (Finset.mem_Icc.mp left.1).1
    have r := (Finset.mem_Icc.mp right.1).1
    have lower := Nat.mul_le_mul l r
    exact (Nat.not_le_of_lt sparse) (by simpa only [pow_two] using (lower.trans (small.trans nrange.2)))
  rw [Finset.card_biUnion pairwise]
  exact Finset.sum_congr rfl (fun p hp => card_multiplesUpTo (Finset.mem_filter.mp hp).2.pos X)

theorem large_factor_obstruction_bound {X B : ℕ} (sparse : X < (B+1)^2)
    (bad : ℕ→Prop) [DecidablePred bad]
    (covered : ∀ p ∈ largePrimes X B, ∀ n ∈ multiplesUpTo X p,bad n) :
    (∑ p ∈ largePrimes X B,X/p) ≤ ((Icc 1 X).filter bad).card := by
  rw [←large_factor_count sparse]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨p,hp,hmem⟩ := Finset.mem_biUnion.mp hn
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmem).1,covered p hp n hmem⟩

end Erdos396SignedCarry

#print axioms Erdos396SignedCarry.large_factor_count
#print axioms Erdos396SignedCarry.large_factor_obstruction_bound
