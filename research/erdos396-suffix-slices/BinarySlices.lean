import BinaryResidueWeight
import UniformWindow

/-! Exact binary tests after fixing a suffix and the high word's trailing zeros. -/

namespace Erdos396Strided

open Erdos396BinaryResidueWeight Erdos396PrefixInterval

def passesBinary (w n : ℕ) : Prop := w+weight (n-w) ≤ 2*weight n

theorem binary_pass_necessary {w n : ℕ} (fit : w ≤ n)
    (divisible : n.descFactorial w∣n.centralBinom) : passesBinary w n := by
  by_contra! fail
  let fuel := 2*n+1
  have pos : 0 < fuel := by dsimp [fuel]; omega
  have cover : 2*n < 2^fuel := (Nat.lt_succ_self _).trans Nat.lt_two_pow_self
  have bad : 0 < sumDeficit 2 w n fuel := by
    rw [binary_deficit_eq_weight fit pos cover]
    dsimp [passesBinary] at fail
    change ¬ w+Erdos396FirstShell.weight (n-w) ≤ 2*Erdos396FirstShell.weight n at fail
    omega
  exact (positive_deficit_excluded Nat.prime_two fit pos cover bad) divisible

theorem suffix_without_borrow {w low high s : ℕ} (fit : w ≤ low) (short : low < 2^s) :
    passesBinary w (low+2^s*high) ↔
      w+weight (low-w) ≤ 2*weight low+weight high := by
  unfold passesBinary
  have difference : low+2^s*high-w=(low-w)+2^s*high := by omega
  rw [difference,weight_block short,weight_block ((Nat.sub_le _ _).trans_lt short)]
  omega

theorem filled_low_weight (t : ℕ) : weight (2^t-1)=t := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    have large : 1 ≤ (2:ℕ)^t := Nat.one_le_two_pow
    have split : (2:ℕ)^(t+1)-1=1+2^1*(2^t-1) := by rw [pow_succ]; omega
    rw [split,weight_block (by decide : (1:ℕ)<2^1),ih]
    have one : weight 1=1 := by decide +kernel
    rw [one]
    omega

theorem suffix_with_borrow {w low upper s t : ℕ}
    (crosses : low < w) (width : w ≤ 2^s) :
    passesBinary w (low+2^s*(2^t+2^(t+1)*upper)) ↔
      w+weight (2^s+low-w)+t ≤ 2*weight low+2+weight upper := by
  have hlow : low < 2^s := crosses.trans_le width
  have highBit : (2:ℕ)^t < 2^(t+1) := by
    rw [pow_succ]
    have pos : 0 < (2:ℕ)^t := by positivity
    omega
  have hfilled : (2:ℕ)^t-1 < 2^(t+1) := (Nat.sub_le _ _).trans_lt highBit
  have short : (2:ℕ)^s+low-w < 2^s := by omega
  have m : 1 ≤ (2:ℕ)^t := Nat.one_le_two_pow
  have sum : (2:ℕ)^s*(2^t-1)+2^s=2^s*2^t := by
    have eq := congrArg (fun z : ℕ => 2^s*z) (Nat.sub_add_cancel m)
    simpa only [Nat.mul_add,Nat.mul_one] using eq
  have difference : low+2^s*(2^t+2^(t+1)*upper)-w =
      (2^s+low-w)+2^s*((2^t-1)+2^(t+1)*upper) := by
    simp only [Nat.mul_add]
    omega
  have one : weight (2^t)=1 := by
    change Erdos396FirstShell.weight (2^t)=1
    rw [Erdos396FirstShell.weight_bitIndices, Nat.bitIndices_two_pow]
    rfl
  unfold passesBinary
  rw [difference,weight_block hlow,weight_block short,weight_block highBit,
    weight_block hfilled,one,filled_low_weight]
  omega

end Erdos396Strided

#print axioms Erdos396Strided.binary_pass_necessary
#print axioms Erdos396Strided.suffix_without_borrow
#print axioms Erdos396Strided.filled_low_weight
#print axioms Erdos396Strided.suffix_with_borrow
