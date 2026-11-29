import Mathlib

/-! At each prime power the valuation deficit is nonincreasing in the remainder. -/

namespace Erdos396PrefixInterval

def scaleContribution (q w r : ℕ) : ℤ :=
  ((w/q : ℕ) : ℤ)+(if r<w%q then 1 else 0)-(if q≤2*r then 1 else 0)

def scaleDeficit (q w n : ℕ) : ℤ :=
  3*((n/q : ℕ) : ℤ)-(((2*n)/q : ℕ) : ℤ)-(((n-w)/q : ℕ) : ℤ)

theorem quotient_window {q w n : ℕ} (positive : 0<q) (fit : w≤n) :
    (n-w)/q + w/q + (if n%q<w%q then 1 else 0)=n/q := by
  let R := (n-w)%q+w%q
  have sumClose : (n-w)+w=n := Nat.sub_add_cancel fit
  have quotient :
      ((n-w)+w)/q = (n-w)/q+w/q+(if q≤R then 1 else 0) := Nat.add_div positive
  rw [sumClose] at quotient
  have remainder : n%q=R%q := by
    calc
      _ = ((n-w)+w)%q := congrArg (fun z : ℕ => z%q) sumClose.symm
      _ = _ := Nat.add_mod _ _ _
  have lo := Nat.mod_lt (n-w) positive
  have hi := Nat.mod_lt w positive
  by_cases carry : q≤R
  · have top : R<2*q := by dsimp [R]; omega
    have upper : R/q<2 := (Nat.div_lt_iff_lt_mul positive).mpr top
    have lower : 1≤R/q := (Nat.le_div_iff_mul_le positive).mpr (by simpa using carry)
    have one : R/q=1 := by omega
    have eq := Nat.div_add_mod R q
    rw [one,Nat.mul_one,← remainder] at eq
    have borrow : n%q < w%q := by dsimp [R] at eq; omega
    simpa only [if_pos carry,if_pos borrow] using quotient.symm
  · have modEq := Nat.mod_eq_of_lt (lt_of_not_ge carry)
    have borrow : ¬ n%q<w%q := by rw [remainder,modEq]; dsimp [R]; omega
    simpa only [if_neg carry,if_neg borrow] using quotient.symm

theorem scale_deficit_eq {q w n : ℕ} (positive : 0<q) (fit : w≤n) :
    scaleDeficit q w n = scaleContribution q w (n%q) := by
  have window := quotient_window positive fit
  have double : (n+n)/q=(n/q)+(n/q)+(if q≤n%q+n%q then 1 else 0) := Nat.add_div positive
  unfold scaleDeficit scaleContribution
  simp only [two_mul] at *
  split_ifs at * <;> omega

theorem scale_contribution_antitone (q w : ℕ) : Antitone (scaleContribution q w) := by
  intro r s order
  unfold scaleContribution
  split_ifs <;> omega

def intervalResidueMax (q lo hi : ℕ) : ℕ :=
  if lo/q=hi/q then hi%q else q-1

theorem mod_le_interval_max {q lo hi n : ℕ} (positive : 0<q)
    (left : lo≤n) (right : n≤hi) : n%q ≤ intervalResidueMax q lo hi := by
  unfold intervalResidueMax
  split_ifs with same
  · have a := Nat.div_le_div_right (c:=q) left
    have b := Nat.div_le_div_right (c:=q) right
    have eq : n/q=hi/q := by omega
    have here := Nat.div_add_mod n q
    rw [eq] at here
    have there := Nat.div_add_mod hi q
    omega
  · exact Nat.le_pred_of_lt (Nat.mod_lt n positive)

theorem scale_deficit_interval_lower {q w lo hi n : ℕ} (positive : 0<q)
    (fit : w≤lo) (left : lo≤n) (right : n≤hi) :
    scaleContribution q w (intervalResidueMax q lo hi) ≤ scaleDeficit q w n := by
  rw [scale_deficit_eq positive (fit.trans left)]
  exact scale_contribution_antitone q w (mod_le_interval_max positive left right)

end Erdos396PrefixInterval

#print axioms Erdos396PrefixInterval.quotient_window
#print axioms Erdos396PrefixInterval.scale_deficit_eq
#print axioms Erdos396PrefixInterval.scale_deficit_interval_lower
