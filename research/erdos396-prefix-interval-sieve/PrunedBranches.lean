import MaskBranches

/-! Join interval and binary-submask certificates into a proof at the root. -/

namespace Erdos396PrefixInterval

open Finset Erdos396FirstShell

theorem full_suffix_submask {m n bits : ℕ}
    (full : n%2^bits=2^bits-1) (left : n-(2^bits-1) ≤ m) (right : m≤n) :
    m &&& n = m := by
  let q : ℕ := 2^bits
  have q0 : 0<q := by dsimp [q]; positivity
  change n%q=q-1 at full
  change n-(q-1) ≤ m at left
  have decomp := Nat.div_add_mod n q
  rw [full] at decomp
  have beginBlock : n-(q-1)=q*(n/q) := by omega
  have above : n/q ≤ m/q := by
    apply (Nat.le_div_iff_mul_le q0).mpr
    rw [Nat.mul_comm, ← beginBlock]
    exact left
  have same : m/q=n/q := le_antisymm (Nat.div_le_div_right right) above
  have high : (m&&&n)/q=m/q := by
    change (m&&&n)/2^bits=m/2^bits
    change m/2^bits=n/2^bits at same
    rw [← Nat.shiftRight_eq_div_pow (m&&&n) bits, Nat.shiftRight_and_distrib]
    simp only [Nat.shiftRight_eq_div_pow]
    rw [same,Nat.and_self]
  have low : (m&&&n)%q=m%q := by
    change (m&&&n)%2^bits=m%2^bits
    rw [Nat.and_mod_two_pow,full]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (Nat.mod_lt m q0)
  have decompAnd := Nat.div_add_mod (m&&&n) q
  rw [high,low] at decompAnd
  exact decompAnd.symm.trans (Nat.div_add_mod m q)

def MaskExcluded (w bits slack endpoint : ℕ) : Prop :=
  ∀ ⦃H : Finset ℕ⦄, H⊆range bits → H.card ≤ slack →
    let n := endpoint-∑ j∈H, (2:ℕ)^j
    ¬ n.descFactorial w ∣ n.centralBinom

theorem root_bound_excludes_earlier_branch {w bits slack endpoint lower : ℕ}
    (bound : ∀ n, n.descFactorial w ∣ n.centralBinom → lower ≤ n)
    (early : endpoint < lower) : MaskExcluded w bits slack endpoint := by
  intro H _ _
  dsimp only
  intro divisible
  exact (not_le_of_gt early) ((bound _ divisible).trans (Nat.sub_le _ _))

theorem single_endpoint_certificate {w bits slack n : ℕ} (last : bits=0 ∨ slack=0)
    (blocked : ¬ n.descFactorial w ∣ n.centralBinom) : MaskExcluded w bits slack n := by
  intro H within card
  have empty : H=∅ := by
    rcases last with zero | zero
    · apply Finset.subset_empty.mp
      simpa [zero] using within
    · exact Finset.card_eq_zero.mp (by omega)
  simpa only [empty,Finset.sum_empty,Nat.sub_zero] using blocked

theorem binary_prefix_obstruction {w bits slack endpoint fuel : ℕ}
    (full : endpoint%2^bits=2^bits-1)
    (fit : w ≤ endpoint-removalCap bits slack) (positive : 0<fuel)
    (covered : 2*endpoint<2^fuel) (bad : 2*weight endpoint < w+weight (endpoint-w)) :
    MaskExcluded w bits slack endpoint := by
  intro H within card
  let n := endpoint-∑ j∈H, (2:ℕ)^j
  change ¬ n.descFactorial w ∣ n.centralBinom
  have low := Nat.sub_le_sub_left (removal_sum_le within card) endpoint
  have cap : removalCap bits slack ≤ 2^bits-1 := by
    have p : 0<(2:ℕ)^(bits-slack) := by positivity
    unfold removalCap
    omega
  have left : endpoint-(2^bits-1)≤n := (Nat.sub_le_sub_left cap _).trans low
  have right : n≤endpoint := Nat.sub_le _ _
  exact binary_obstruction_for_all_submasks positive covered bad n
    (full_suffix_submask full left right) (fit.trans low)

theorem combine_mask_certificates {w bits slack endpoint : ℕ}
    (keep : MaskExcluded w bits (slack+1) endpoint)
    (clear : MaskExcluded w bits slack (endpoint-2^bits)) :
    MaskExcluded w (bits+1) (slack+1) endpoint := by
  intro H within card
  dsimp only
  by_cases chosen : bits∈H
  · have sub : H.erase bits ⊆ range bits := by
      intro j hj
      have h := mem_range.mp (within (mem_of_mem_erase hj))
      have neq := ne_of_mem_erase hj
      exact mem_range.mpr (by omega)
    have hcard : (H.erase bits).card ≤ slack := by
      have eq := card_erase_add_one chosen
      omega
    have add := Finset.sum_erase_add H (fun j : ℕ => (2:ℕ)^j) chosen
    have split : (∑ j∈H, (2:ℕ)^j) = 2^bits+(∑ j∈H.erase bits, (2:ℕ)^j) := by
      rw [Nat.add_comm]
      exact add.symm
    rw [split,← Nat.sub_sub]
    exact clear sub hcard
  · have sub : H⊆range bits := by
      intro j hj
      have inRange := mem_range.mp (within hj)
      have neq : j≠bits := fun e => chosen (e ▸ hj)
      exact mem_range.mpr (by omega)
    exact keep sub card

theorem bound_from_pruned_root {w slack n : ℕ}
    (certified : MaskExcluded w (demand w+slack) slack (2^(demand w+slack)-1))
    (divisible : n.descFactorial w ∣ n.centralBinom) : 2^(demand w+slack) ≤ n := by
  by_contra! below
  obtain ⟨H, sub, card, value⟩ := missing_bits (binary_demand_le divisible) below
  have notDvd := certified sub card
  dsimp only at notDvd
  rw [← value] at notDvd
  exact notDvd divisible

end Erdos396PrefixInterval

#print axioms Erdos396PrefixInterval.full_suffix_submask
#print axioms Erdos396PrefixInterval.root_bound_excludes_earlier_branch
#print axioms Erdos396PrefixInterval.single_endpoint_certificate
#print axioms Erdos396PrefixInterval.binary_prefix_obstruction
#print axioms Erdos396PrefixInterval.combine_mask_certificates
#print axioms Erdos396PrefixInterval.bound_from_pruned_root
