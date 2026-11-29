import LeafCoverage
import BinaryResidueWeight

/-! Check the binary witness with four independently checked byte lookups. -/
namespace Erdos396KernelShell

open Erdos396FirstShell

private def byteTable : ℕ :=
  0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110

def byteWeight (n : ℕ) : ℕ := (byteTable >>> (4*n)) &&& 15

private theorem byte_table_exact : ∀ i : Fin 256,
    byteWeight i.val = Erdos396BinaryResidueWeight.weight i.val := by
  decide +kernel

theorem byte_weight_eq {n : ℕ} (fits : n<256) :
    byteWeight n = Erdos396BinaryResidueWeight.weight n :=
  byte_table_exact ⟨n,fits⟩

def byteSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | b+1, n => byteWeight (n%256)+byteSum b (n/256)

private theorem weight_split_byte (n : ℕ) : Erdos396BinaryResidueWeight.weight n =
    Erdos396BinaryResidueWeight.weight (n%256)+Erdos396BinaryResidueWeight.weight (n/256) := by
  have decomp : n%256+2^8*(n/256)=n := by
    simpa only [Nat.reducePow,add_comm] using Nat.div_add_mod n 256
  have fit : n%256<2^8 := Nat.mod_lt _ (by decide)
  exact (congrArg Erdos396BinaryResidueWeight.weight decomp.symm).trans
    (Erdos396BinaryResidueWeight.weight_block fit)

theorem byte_sum_sound {b n : ℕ} (fits : n<256^b) :
    byteSum b n=Erdos396BinaryResidueWeight.weight n := by
  induction b generalizing n with
  | zero =>
    have zero : n=0 := by simpa using fits
    subst n
    decide +kernel
  | succ b ih =>
    have high : n/256<256^b := (Nat.div_lt_iff_lt_mul (by decide : 0<256)).mpr
      (by simpa only [pow_succ] using fits)
    rw [byteSum,byte_weight_eq (Nat.mod_lt _ (by decide)), ih high, ←weight_split_byte]

def byteBinaryBad (fuel w n : ℕ) : Bool :=
  (decide (n<256^4) && decide (n<2^fuel)) &&
    decide (2*byteSum 4 n < w+byteSum 4 (n-w))

private theorem byte_binary_sound {P E : List ℕ} {fuel w n : ℕ}
    (ok : byteBinaryBad fuel w n=true) : endpointTest P E fuel w n=true := by
  simp only [byteBinaryBad,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨wide,amp⟩,bad⟩ := ok
  rw [byte_sum_sound wide,byte_sum_sound ((Nat.sub_le _ _).trans_lt wide)] at bad
  have binary : 2*digitSumFuel 2 fuel n < w+digitSumFuel 2 fuel (n-w) := by
    rw [digit_sum_fuel_eq (by decide) amp, digit_sum_fuel_eq (by decide) ((Nat.sub_le _ _).trans_lt amp)]
    exact bad
  simp only [endpointTest,Bool.or_eq_true,decide_eq_true_eq]
  exact Or.inr (Or.inl binary)

def byteTapeLeaf (P E : List ℕ) (fuel w n p : ℕ) : Bool :=
  if p=2 then byteBinaryBad fuel w n else tapeLeaf P E fuel w n p

private theorem byte_leaf_sound (P E : List ℕ) (fuel w n p : ℕ)
    (ok : byteTapeLeaf P E fuel w n p=true) : endpointTest P E fuel w n=true := by
  by_cases binary : p=2
  · exact byte_binary_sound (by simpa only [byteTapeLeaf,if_pos binary] using ok)
  · exact tape_leaf_sound P E fuel w n p (by simpa only [byteTapeLeaf,if_neg binary] using ok)

theorem replay_byte_prefix {P E : List ℕ} {fuel w bits slack n : ℕ} {tape : List ℕ}
    (verified : witnessMasks (byteTapeLeaf P E fuel w) bits slack n tape=some []) :
    checkMasks (endpointTest P E fuel w) bits slack n=true :=
  witness_masks_sound (fun a p => byte_leaf_sound P E fuel w a p) verified

end Erdos396KernelShell

#print axioms Erdos396KernelShell.byte_weight_eq
#print axioms Erdos396KernelShell.byte_sum_sound
#print axioms Erdos396KernelShell.replay_byte_prefix
