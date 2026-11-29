import PowerDeficit

/-! Reading residues from the least significant end of the base-p expansion. -/

namespace Erdos396DigitInterval

open Erdos396PrefixInterval

def radixDigit (p j x : ℕ) : ℕ := (x/p^j)%p

theorem residue_succ (p j x : ℕ) :
    x%p^(j+1) = x%p^j+p^j*radixDigit p j x := by
  rw [pow_succ]
  have expansion := Nat.div_add_mod (x%(p^j*p)) (p^j)
  rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod] at expansion
  simpa only [radixDigit, Nat.add_comm] using expansion.symm

private theorem less_of_digit_less {q a b r s : ℕ}
    (rSmall : r < q) (less : a < b) : r+q*a < s+q*b := by
  calc
    r+q*a < q*(a+1) := by rw [Nat.mul_succ]; omega
    _ ≤ q*b := Nat.mul_le_mul_left _ less
    _ ≤ s+q*b := by omega

theorem residue_less_succ {p j x y : ℕ} (positive : 0 < p) :
    x%p^(j+1) < y%p^(j+1) ↔
      radixDigit p j x < radixDigit p j y ∨
      (radixDigit p j x = radixDigit p j y ∧ x%p^j < y%p^j) := by
  have hx := Nat.mod_lt x (pow_pos positive j)
  have hy := Nat.mod_lt y (pow_pos positive j)
  rw [residue_succ,residue_succ]
  rcases lt_trichotomy (radixDigit p j x) (radixDigit p j y) with lt | eq | gt
  · have h := less_of_digit_less (s:=y%p^j) hx lt
    simp [lt,h]
  · simp [eq]
  · have h := less_of_digit_less (s:=x%p^j) hy gt
    simp [not_lt_of_ge gt.le,gt.ne',not_lt_of_ge h.le]

private theorem radix_carry_div {q r : ℕ} (positive : 0 < q) (small : r < q) :
    (2*r)/q = if q ≤ 2*r then 1 else 0 := by
  have lt : (2*r)/q < 2 := (Nat.div_lt_iff_lt_mul positive).mpr (by omega)
  by_cases h : q ≤ 2*r
  · have lo : 1 ≤ (2*r)/q :=
      (Nat.le_div_iff_mul_le positive).mpr (by simpa using h)
    rw [if_pos h]
    omega
  · rw [if_neg h, Nat.div_eq_of_lt (lt_of_not_ge h)]

theorem radix_carry_succ {p j n : ℕ} (positive : 0 < p) :
    p^(j+1) ≤ 2*(n%p^(j+1)) ↔
      p ≤ 2*radixDigit p j n+(if p^j ≤ 2*(n%p^j) then 1 else 0) := by
  have pPower : 0 < p^j := pow_pos positive _
  have expansion : 2*(n%p^(j+1)) = 2*(n%p^j)+p^j*(2*radixDigit p j n) := by
    rw [residue_succ]
    ring
  rw [expansion]
  rw [pow_succ, Nat.mul_comm (p^j) p, ← Nat.le_div_iff_mul_le pPower]
  rw [Nat.add_mul_div_left _ _ pPower, radix_carry_div pPower (Nat.mod_lt _ pPower)]
  omega

structure State where
  widthBorrow : Bool
  doublingCarry : Bool
  lowerBorrow : Bool
  upperBorrow : Bool
deriving DecidableEq, Repr

def start : State := ⟨false,false,false,false⟩

def actualState (p w lo hi j n : ℕ) : State :=
  ⟨decide (n%p^j < w%p^j), decide (p^j ≤ 2*(n%p^j)),
    decide (n%p^j < lo%p^j), decide (hi%p^j < n%p^j)⟩

def nextLess (a b : ℕ) (previous : Bool) : Bool :=
  decide (a < b) || (decide (a = b) && previous)

def step (p w lo hi j d : ℕ) (state : State) : State :=
  ⟨nextLess d (radixDigit p j w) state.widthBorrow,
    decide (p ≤ 2*d+state.doublingCarry.toNat),
    nextLess d (radixDigit p j lo) state.lowerBorrow,
    nextLess (radixDigit p j hi) d state.upperBorrow⟩

theorem actual_start (p w lo hi n : ℕ) :
    actualState p w lo hi 0 n = start := by
  simp [actualState,start,Nat.mod_one]

theorem actual_step {p w lo hi j n : ℕ} (positive : 0 < p) :
    step p w lo hi j (radixDigit p j n) (actualState p w lo hi j n) =
      actualState p w lo hi (j+1) n := by
  have compare (x y : ℕ) :
      nextLess (radixDigit p j x) (radixDigit p j y) (decide (x%p^j < y%p^j)) =
        decide (x%p^(j+1) < y%p^(j+1)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [nextLess,Bool.or_eq_true_iff,Bool.and_eq_true_iff,decide_eq_true_eq]
    exact (residue_less_succ positive).symm
  have carryNat {P : Prop} [Decidable P] : (decide P).toNat = (if P then 1 else 0) := by
    by_cases h : P <;> simp [h]
  have carry :
      decide (p ≤ 2*radixDigit p j n+(decide (p^j ≤ 2*(n%p^j))).toNat) =
        decide (p^(j+1) ≤ 2*(n%p^(j+1))) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,carryNat]
    exact (radix_carry_succ positive).symm
  change
    State.mk (nextLess _ _ (decide (n%p^j < w%p^j)))
      (decide (p ≤ 2*radixDigit p j n+(decide (p^j ≤ 2*(n%p^j))).toNat))
      (nextLess _ _ (decide (n%p^j < lo%p^j)))
      (nextLess _ _ (decide (hi%p^j < n%p^j))) = _
  rw [compare n w,carry,compare n lo,compare hi n]
  rfl

def reward (p w j : ℕ) (s : State) : ℤ :=
  ((w/p^j : ℕ):ℤ)+(s.widthBorrow.toNat:ℤ)-(s.doublingCarry.toNat:ℤ)

theorem reward_actual {p w lo hi j n : ℕ} (positive : 0 < p) (fit : w ≤ n) :
    reward p w j (actualState p w lo hi j n) = scaleDeficit (p^j) w n := by
  rw [scale_deficit_eq (pow_pos positive j) fit]
  unfold reward actualState scaleContribution
  dsimp only
  by_cases borrow : n%p^j < w%p^j <;> by_cases carry : p^j ≤ 2*(n%p^j) <;>
    simp [borrow,carry]

end Erdos396DigitInterval

#print axioms Erdos396DigitInterval.residue_succ
#print axioms Erdos396DigitInterval.residue_less_succ
#print axioms Erdos396DigitInterval.radix_carry_succ
#print axioms Erdos396DigitInterval.actual_step
#print axioms Erdos396DigitInterval.reward_actual
