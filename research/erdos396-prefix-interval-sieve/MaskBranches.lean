import UniformWindow

/-! A prefix interval covers every allowed removal of low binary digits. -/

namespace Erdos396PrefixInterval

open Finset

def removalCap (bits slack : ℕ) : ℕ := 2^bits-2^(bits-slack)

private theorem removalCap_step (bits slack : ℕ) :
    removalCap bits slack ≤ removalCap (bits+1) slack := by
  have oldLe : (2:ℕ)^(bits-slack) ≤ 2^bits :=
    pow_le_pow_right' (by decide) (Nat.sub_le _ _)
  have newLe : (2:ℕ)^(bits+1-slack) ≤ 2^(bits-slack)*2 := by
    calc
      _ ≤ 2^(bits-slack+1) := pow_le_pow_right' (by decide) (by omega)
      _ = _ := pow_succ 2 _
  have twice : (2:ℕ)^(bits+1)=2^bits*2 := pow_succ 2 bits
  unfold removalCap
  rw [twice]
  omega

theorem removal_sum_le {bits slack : ℕ} {H : Finset ℕ}
    (within : H ⊆ range bits) (card : H.card ≤ slack) :
    (∑ j∈H, (2:ℕ)^j) ≤ removalCap bits slack := by
  induction bits generalizing slack H with
  | zero =>
    have empty : H=∅ := Finset.subset_empty.mp (by simpa using within)
    rw [empty, Finset.sum_empty]
    exact Nat.zero_le _
  | succ bits ih =>
    by_cases present : bits∈H
    · have rest : H.erase bits ⊆ range bits := by
        intro j hj
        have le := mem_range.mp (within (mem_of_mem_erase hj))
        have ne := ne_of_mem_erase hj
        exact mem_range.mpr (by omega)
      have size : (H.erase bits).card+1=H.card := card_erase_add_one present
      have slackPos : 0<slack := by omega
      have hRest := ih rest (show (H.erase bits).card ≤ slack-1 by omega)
      have total := Finset.sum_erase_add H (fun j : ℕ => (2:ℕ)^j) present
      have shift : bits+1-slack=bits-(slack-1) := by omega
      have oldLe : (2:ℕ)^(bits-(slack-1)) ≤ 2^bits :=
        pow_le_pow_right' (by decide) (Nat.sub_le _ _)
      have twice : (2:ℕ)^(bits+1)=2^bits*2 := pow_succ 2 bits
      rw [removalCap,shift,twice]
      unfold removalCap at hRest
      omega
    · have rest : H ⊆ range bits := by
        intro j hj
        have le := mem_range.mp (within hj)
        have different : j≠bits := fun equal => present (equal ▸ hj)
        exact mem_range.mpr (by omega)
      exact (ih rest card).trans (removalCap_step bits slack)

theorem prefix_interval_obstruction {p w bits slack endpoint fuel : ℕ} (prime : p.Prime)
    (fit : w ≤ endpoint-removalCap bits slack) (positive : 0<fuel)
    (covered : 2*endpoint < p^fuel)
    (deficit : 0 < intervalDeficit p w (endpoint-removalCap bits slack) endpoint fuel)
    {H : Finset ℕ} (within : H ⊆ range bits) (card : H.card ≤ slack) :
    let n := endpoint-∑ j∈H, (2:ℕ)^j
    ¬ n.descFactorial w ∣ n.centralBinom := by
  dsimp only
  exact uniform_window_obstruction prime fit positive covered deficit _
    (Nat.sub_le_sub_left (removal_sum_le within card) _)
    (Nat.sub_le _ _)

end Erdos396PrefixInterval

#print axioms Erdos396PrefixInterval.removal_sum_le
#print axioms Erdos396PrefixInterval.prefix_interval_obstruction
