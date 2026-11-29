import Midpoint

/-! A complete first-offset classification for a prescribed valuation demand. -/

namespace Erdos396Window

open Nat Erdos396PrimePowerBlocks

def capacity (p e u r : ℕ) : ℕ := padicValNat p (p^e*u+r).centralBinom

def firstOffset (p e supply spill demand : ℕ) : Option ℕ :=
  if demand ≤ supply then some 0
  else if demand ≤ supply+e then some (midpoint p (demand-supply))
  else if demand ≤ supply+e+spill then some (midpoint p e)
  else none

def FirstPayment (p e u demand first : ℕ) : Prop :=
  first < p^e ∧ demand ≤ capacity p e u first ∧
    ∀ r < first, capacity p e u r < demand

/-- Below the midpoint, a positive deficit costs one layer per extra carry.
At the midpoint all lower layers and the full spill become available. -/
theorem first_offset_correct {p e : ℕ} (hp : p.Prime) (hp2 : p≠2) (he : 0 < e) (u d : ℕ) :
    match firstOffset p e (padicValNat p u.centralBinom) (padicValNat p (2*u+1)) d with
    | some first => FirstPayment p e u d first
    | none => ∀ r < p^e, capacity p e u r < d := by
  let s := padicValNat p u.centralBinom
  let t := padicValNat p (2*u+1)
  change match firstOffset p e s t d with
  | some first => FirstPayment p e u d first
  | none => ∀ r < p^e, capacity p e u r < d
  have Ppos : 0 < p^e := pow_pos hp.pos _
  have mid := midpoint_inside hp hp2 he
  have valuation (r : ℕ) (hr : r < p^e) :
      capacity p e u r = s + padicValNat p r.centralBinom +
        (if p^e ≤ 2*r then t else 0) := central_binom_block hp e u r hr
  by_cases enough : d ≤ s
  · simp only [firstOffset, if_pos enough]
    refine ⟨Ppos, ?_, fun r hr => False.elim (Nat.not_lt_zero r hr)⟩
    rw [valuation 0 Ppos]
    simpa [Nat.not_le_of_gt Ppos] using enough
  · by_cases small : d ≤ s+e
    · simp only [firstOffset, if_neg enough, if_pos small]
      have pos : 0 < d-s := by omega
      have de : d-s ≤ e := by omega
      have locate := midpoint_mono hp de
      have mlt := locate.trans_lt mid
      refine ⟨mlt, ?_, ?_⟩
      · rw [valuation _ mlt, midpoint_exact hp hp2 pos]
        omega
      · intro r hr
        have rm := hr.trans_le locate
        have rlt := rm.trans mid
        have nospill := Nat.not_le_of_gt (below_midpoint hp hp2 rm)
        have prior := carry_lt_of_double_lt_power hp pos (below_midpoint hp hp2 hr)
        rw [valuation _ rlt, if_neg nospill]
        omega
    · by_cases fits : d ≤ s+e+t
      · simp only [firstOffset, if_neg enough, if_neg small, if_pos fits]
        have crossing : p^e ≤ 2*midpoint p e := by
          have eq := midpoint_doubled hp hp2 e
          omega
        refine ⟨mid, ?_, ?_⟩
        · rw [valuation _ mid, midpoint_exact hp hp2 he, if_pos crossing]
          exact fits
        · intro r hr
          have rlt := hr.trans mid
          have nospill := Nat.not_le_of_gt (below_midpoint hp hp2 hr)
          have prior := block_remainder_carry_cap hp rlt
          rw [valuation _ rlt, if_neg nospill]
          omega
      · simp only [firstOffset, if_neg enough, if_neg small, if_neg fits]
        intro r hr
        have prior := block_remainder_carry_cap hp hr
        rw [valuation r hr]
        split <;> omega

end Erdos396Window

#print axioms Erdos396Window.first_offset_correct
