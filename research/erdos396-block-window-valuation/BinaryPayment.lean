import FirstPayment

/-! Binary blocks admit a closed first-offset formula, with no spill valuation. -/

namespace Erdos396Window

open Nat Erdos396PrimePowerBlocks

private theorem binary_block (e u r : ℕ) (hr : r < 2^e) :
    capacity 2 e u r = padicValNat 2 u.centralBinom + padicValNat 2 r.centralBinom := by
  have spill : padicValNat 2 (2*u+1)=0 :=
    padicValNat.eq_zero_of_not_dvd (by omega)
  unfold capacity
  rw [central_binom_block Nat.prime_two e u r hr, spill]
  simp

private theorem binary_digit (u r : ℕ) (hr : r < 2) :
    padicValNat 2 (2*u+r).centralBinom = padicValNat 2 u.centralBinom + r := by
  have h := binary_block 1 u r (by simpa using hr)
  unfold capacity at h
  rw [pow_one] at h
  interval_cases r
  · simpa using h
  · have one : padicValNat 2 (1:ℕ).centralBinom = 1 := by decide +kernel
    simpa only [one] using h

theorem binary_power_lower (r : ℕ) : 2^(padicValNat 2 r.centralBinom) ≤ r+1 := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases z : r=0
    · subst r
      simp
    · let q := r/2
      let b := r%2
      have qr : q < r := Nat.div_lt_self (by omega) (by decide)
      have cap := ih q qr
      have decomposition : 2*q+b=r := Nat.div_add_mod r 2
      have b2 : b < 2 := Nat.mod_lt _ (by decide)
      have formula := binary_digit q b b2
      rw [decomposition] at formula
      have pos : 2^(padicValNat 2 q.centralBinom) ≤ q+1 := cap
      rcases (show b=0 ∨ b=1 by omega) with h | h
      · rw [formula, h, add_zero]
        omega
      · rw [formula, h, pow_succ]
        omega

theorem binary_all_ones (d : ℕ) : padicValNat 2 (2^d-1).centralBinom = d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := binary_digit (2^d-1) 1 (by decide)
    have pos : 0 < (2:ℕ)^d := pow_pos (by decide) _
    have eq : 2*(2^d-1)+1 = 2^(d+1)-1 := by
      rw [pow_succ]
      omega
    rw [eq, ih] at h
    exact h

def binaryFirstOffset (e supply demand : ℕ) : Option ℕ :=
  if demand ≤ supply+e then some (2^(demand-supply)-1) else none

theorem binary_first_offset_correct (e u d : ℕ) :
    match binaryFirstOffset e (padicValNat 2 u.centralBinom) d with
    | some first => FirstPayment 2 e u d first
    | none => ∀ r < 2^e, capacity 2 e u r < d := by
  let s := padicValNat 2 u.centralBinom
  change match binaryFirstOffset e s d with
  | some first => FirstPayment 2 e u d first
  | none => ∀ r < 2^e, capacity 2 e u r < d
  by_cases fits : d ≤ s+e
  · simp only [binaryFirstOffset, if_pos fits]
    have de : d-s ≤ e := by omega
    have power := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) de
    have inside : 2^(d-s)-1 < 2^e := by
      have pos : 0 < (2:ℕ)^(d-s) := pow_pos (by decide) _
      omega
    refine ⟨inside, ?_, ?_⟩
    · rw [binary_block e u _ inside, binary_all_ones]
      change d ≤ s+(d-s)
      omega
    · intro r hr
      have inBlock := hr.trans inside
      have actual := binary_power_lower r
      have prior : padicValNat 2 r.centralBinom < d-s := by
        by_contra! no
        have opposite := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) no
        omega
      rw [binary_block e u r inBlock]
      change s+padicValNat 2 r.centralBinom < d
      omega
  · simp only [binaryFirstOffset, if_neg fits]
    intro r hr
    have cap := block_remainder_carry_cap Nat.prime_two hr
    rw [binary_block e u r hr]
    change s+padicValNat 2 r.centralBinom < d
    omega

end Erdos396Window

#print axioms Erdos396Window.binary_power_lower
#print axioms Erdos396Window.binary_all_ones
#print axioms Erdos396Window.binary_first_offset_correct
