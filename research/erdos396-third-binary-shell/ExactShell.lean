import BinaryShell

/-! Fixing the highest bit removes it from the list of possible holes. -/

namespace Erdos396FirstShell

open Finset

def shellEndpoints (m extra : ℕ) : Finset ℕ :=
  ((range (extra+1)).biUnion (fun j => (range (m+extra-1)).powersetCard j)).image
    (fun holes => 2^(m+extra)-1-∑ k ∈ holes, (2:ℕ)^k)

theorem shell_endpoints_card (m extra : ℕ) :
    (shellEndpoints m extra).card ≤ ∑ j ∈ range (extra+1), (m+extra-1).choose j := by
  unfold shellEndpoints
  apply card_image_le.trans
  apply card_biUnion_le.trans
  simp only [card_powersetCard, card_range, le_refl]

theorem shell_endpoint {m extra n : ℕ} (positive : 0 < m+extra)
    (weight_ok : m ≤ weight n) (lo : 2^(m+extra-1) ≤ n) (hi : n < 2^(m+extra)) :
    n ∈ shellEndpoints m extra := by
  obtain ⟨H, sub, card, value⟩ := missing_bits weight_ok hi
  let top := m+extra-1
  have top_succ : m+extra = top+1 := by dsimp [top]; omega
  have one : top ∉ H := by
    intro yes
    have le : (2:ℕ)^top ≤ ∑ j ∈ H, (2:ℕ)^j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le ((2:ℕ)^j)) yes
    have impossible (pow total endpoint : ℕ) (hp : 0 < pow)
        (hl : pow ≤ endpoint) (hs : pow ≤ total)
        (equals : endpoint = 2*pow-1-total) : False := by
      omega
    apply impossible ((2:ℕ)^top) _ n (by positivity) lo le
    calc
      n = 2^(m+extra)-1-∑ j ∈ H, (2:ℕ)^j := value
      _ = _ := by rw [top_succ, pow_succ, Nat.mul_comm ((2:ℕ)^top) 2]
  have lower : H ⊆ range top := by
    intro j hj
    have jle := mem_range.mp (sub hj)
    rw [top_succ] at jle
    rcases (show j < top ∨ j = top by omega) with smaller | same
    · exact mem_range.mpr smaller
    · exact (one (same ▸ hj)).elim
  apply mem_image.mpr
  refine ⟨H, mem_biUnion.mpr ⟨H.card, mem_range.mpr (Nat.lt_succ_of_le card), ?_⟩, value.symm⟩
  exact mem_powersetCard.mpr ⟨lower, rfl⟩

theorem divisibility_shell_endpoint {w extra n : ℕ} (positive : 0 < demand w+extra)
    (h : n.descFactorial w ∣ n.centralBinom)
    (lo : 2^(demand w+extra-1) ≤ n) (hi : n < 2^(demand w+extra)) :
    n ∈ shellEndpoints (demand w) extra :=
  shell_endpoint positive (binary_demand_le h) lo hi

#print axioms Erdos396FirstShell.shell_endpoints_card
#print axioms Erdos396FirstShell.shell_endpoint
#print axioms Erdos396FirstShell.divisibility_shell_endpoint

end Erdos396FirstShell
