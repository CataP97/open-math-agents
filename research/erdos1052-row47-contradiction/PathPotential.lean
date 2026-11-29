import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! Finite-depth reciprocal potentials with a bound for unseen large multipliers. -/

namespace Erdos1052Row47Paths

open Finset

def cost (r : ℕ) : ℚ := 1/((r:ℚ)+1)

def generic (r : ℕ) : ℚ := 2/((r:ℚ)-1)

def tail (r : ℕ) : ℚ := 2/(94*(r:ℚ)-2)

def multipliers (budget r : ℕ) : Finset ℕ :=
  (Ico 2 94).filter fun m =>
    m%2=0 ∧ ordCompl[2] m ∣ 81 ∧ (m*r-1).Prime ∧
      ((ordCompl[2] m ∣ 3^budget) ∨ 20000 ≤ m*r-1) ∧
      m*r-1 ∉ ({7,17,23,31,47,67,83,331,661}:Finset ℕ)

def gains (previous : ℕ → ℚ) (budget r : ℕ) : Finset ℚ :=
  insert (tail r) ((multipliers budget r).image (fun m => previous (m*r-1)))

theorem gains_nonempty (previous : ℕ→ℚ) (budget r : ℕ) : (gains previous budget r).Nonempty :=
  ⟨tail r,Finset.mem_insert_self ..⟩

def potential (budget : ℕ) : ℕ → ℕ → ℚ
  | 0,r => generic r
  | d+1,r => min (potential budget d r) (if 20000 ≤ r then generic r else
      cost r + (gains (fun i => potential budget d i) budget r).max' (gains_nonempty ..))

theorem potential_succ_le (b d r : ℕ) : potential b (d+1) r ≤ potential b d r := by
  rw [potential]
  exact min_le_left _ _

theorem potential_le_generic (b d r : ℕ) : potential b d r ≤ generic r := by
  induction d with
  | zero => rfl
  | succ d ih => exact (potential_succ_le b d r).trans ih

private theorem tail_positive {r : ℕ} (r3 : 3 < r) : 0 ≤ tail r := by
  have rr : (3:ℚ) < r := by exact_mod_cast r3
  unfold tail
  apply div_nonneg <;> linarith

private theorem cost_le_generic {r : ℕ} (r3 : 3 < r) : cost r ≤ generic r := by
  have rr : (3:ℚ) < r := by exact_mod_cast r3
  unfold cost generic
  apply (div_le_div_iff₀ (by positivity) (by linarith)).mpr
  linarith

theorem cost_le_potential (b d r : ℕ) (r3 : 3 < r) : cost r ≤ potential b d r := by
  induction d with
  | zero => exact cost_le_generic r3
  | succ d ih =>
    rw [potential]
    apply le_min ih
    split
    · exact cost_le_generic r3
    · apply le_add_of_nonneg_right
      exact (tail_positive r3).trans (Finset.le_max' _ _ (Finset.mem_insert_self ..))

private theorem generic_step {r i : ℕ} (r3 : 3 < r) (i3 : 3 < i) (grow : 2*r ≤ i+1) :
    cost r+generic i ≤ generic r := by
  have rr : (3:ℚ) < r := by exact_mod_cast r3
  have ii : (3:ℚ) < i := by exact_mod_cast i3
  have gr : (2:ℚ)*r ≤ i+1 := by exact_mod_cast grow
  have h1 : cost r ≤ 1/((r:ℚ)-1) := by
    unfold cost
    apply (div_le_div_iff₀ (by positivity) (by linarith)).mpr
    linarith
  have h2 : generic i ≤ 1/((r:ℚ)-1) := by
    unfold generic
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  exact (add_le_add h1 h2).trans_eq (by unfold generic; ring)

theorem potential_step {r i b : ℕ} (r3 : 3 < r) (i3 : 3 < i) (grow : 2*r ≤ i+1)
    (edge : 94*r ≤ i+1 ∨ ∃ m ∈ multipliers b r, i=m*r-1) (d : ℕ) :
    cost r+potential b d i ≤ potential b d r := by
  induction d with
  | zero => exact generic_step r3 i3 grow
  | succ d ih =>
    have prev := potential_succ_le b d i
    change cost r+potential b (d+1) i ≤ min (potential b d r) (if 20000 ≤ r then generic r else
      cost r+(gains (fun j => potential b d j) b r).max' (gains_nonempty ..))
    apply le_min ((add_le_add_right prev _).trans ih)
    split
    · exact (add_le_add_right (potential_le_generic b (d+1) i) _).trans (generic_step r3 i3 grow)
    · apply add_le_add_right
      rcases edge with big | ⟨m,allowed,same⟩
      · have rr : (3:ℚ) < r := by exact_mod_cast r3
        have ii : (3:ℚ) < i := by exact_mod_cast i3
        have gr : (94:ℚ)*r ≤ i+1 := by exact_mod_cast big
        have cap : generic i ≤ tail r := by
          unfold generic tail
          apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
          linarith
        exact ((potential_le_generic b (d+1) i).trans cap).trans
          (Finset.le_max' _ _ (Finset.mem_insert_self ..))
      · refine prev.trans (Finset.le_max' _ _ (Finset.mem_insert_of_mem ?_))
        exact Finset.mem_image.mpr ⟨m,allowed,by rw [same]⟩

end Erdos1052Row47Paths

#print axioms Erdos1052Row47Paths.potential_step
#print axioms Erdos1052Row47Paths.cost_le_potential
