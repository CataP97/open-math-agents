import AnchorCertificate
import Mathlib.Data.Nat.ModEq

/-! An explicit class pays the entire valuation at a selected prime,
including all other occurrences of that prime in the window. -/

namespace Erdos396PowerShift

open Finset Erdos396Witness

private theorem remainder_sub_power {x a b z : ℕ} (aPos : 0 < a) (zPos : 0 < z)
    (zb : z ≤ b) (ba : b ∣ a) (res : x ≡ a-z [MOD a]) :
    x%b=b-z := by
  have small : b ≤ a := Nat.le_of_dvd aPos ba
  have a_b : b ∣ a-b := Nat.dvd_sub ba (dvd_refl b)
  have q : (b-z) ≡ (a-z) [MOD b] := by
    apply (Nat.modEq_iff_dvd' (show b-z ≤ a-z by omega)).mpr
    have eq : a-z-(b-z)=a-b := by omega
    rwa [eq]
  have xq := res.of_dvd ba
  change x%b=(a-z)%b at xq
  change (b-z)%b=(a-z)%b at q
  rw [xq,←q,Nat.mod_eq_of_lt (by omega : b-z < b)]

theorem high_carries {p x e k levels : ℕ} (p2 : 2 ≤ p) (cut : e+k < levels)
    (res : x ≡ p^(e+k)-p^e [MOD p^(e+k)]) :
    k ≤ carryCount p x levels := by
  have pp : 0 < p := by omega
  have cardinal : (Ico (e+1) (e+k+1)).card=k := by rw [Nat.card_Ico]; omega
  rw [←cardinal,carryCount]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨lo,hu⟩ := Finset.mem_Ico.mp hi
  have it : i ≤ e+k := by omega
  have power := pow_dvd_pow p it
  have le1 : p^e ≤ p^i := Nat.pow_le_pow_right pp (by omega)
  have le2 : 2*p^e ≤ p^i := by
    have h1 : 2*p^e ≤ p^(e+1) := by
      rw [pow_succ,Nat.mul_comm 2]
      exact Nat.mul_le_mul_left _ p2
    exact h1.trans (Nat.pow_le_pow_right pp lo)
  have rem := remainder_sub_power (pow_pos pp _) (pow_pos pp _) le1 power res
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
  rw [rem]
  omega

theorem valuation_anchor_residue {p x e k : ℕ} (pr : p.Prime) (xp : 0 < x)
    (kpos : 0 < k) (res : x ≡ p^(e+k)-p^e [MOD p^(e+k)]) :
    p^e ∣ x ∧ x.factorization p=e := by
  have r0 := remainder_sub_power (pow_pos pr.pos (e+k)) (pow_pos pr.pos e) le_rfl
    (pow_dvd_pow p (show e ≤ e+k by omega)) res
  have dx : p^e ∣ x := Nat.dvd_of_mod_eq_zero (r0.trans (Nat.sub_self _))
  refine ⟨dx,le_antisymm ?_ ((pr.pow_dvd_iff_le_factorization xp.ne').mp dx)⟩
  by_contra! high
  have r1 := remainder_sub_power (pow_pos pr.pos (e+k)) (pow_pos pr.pos e)
    (Nat.pow_le_pow_right pr.pos (show e ≤ e+1 by omega))
    (pow_dvd_pow p (show e+1 ≤ e+k by omega)) res
  have strict : p^e < p^(e+1) := Nat.pow_lt_pow_right pr.one_lt (by omega)
  have div : p^(e+1) ∣ x := (pr.pow_dvd_iff_le_factorization xp.ne').mpr (by omega)
  rw [Nat.mod_eq_zero_of_dvd div] at r1
  omega

/-- The number of controlled high digits plus the offset carries pays a prime. -/
theorem prime_paid_by_residue {p x i j e k : ℕ} (pr : p.Prime) (live : j < x)
    (short : i+j < p^e) (kpos : 0 < k)
    (res : x ≡ p^(e+k)-p^e [MOD p^(e+k)])
    (budget : e+i.factorial.factorization p+j.factorial.factorization p ≤ 
      k+i.centralBinom.factorization p) :
    ((x+i).descFactorial (i+j+1)).factorization p ≤ (x+i).centralBinom.factorization p := by
  obtain ⟨anchor,value⟩ := valuation_anchor_residue pr (by omega) kpos res
  let levels := max (e+k+1) ((x+i)+(x+i))
  have cut1 : e+k < levels := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left ..)
  have cut2 : e+1 ≤ levels := by omega
  have upper : (x+i)+(x+i) < p^levels :=
    (Nat.lt_pow_self (n:=(x+i)+(x+i)) pr.one_lt).trans_le
      (Nat.pow_le_pow_right pr.pos (le_max_right ..))
  have high := high_carries pr.two_le cut1 res
  have pre : x+x < p^levels := by omega
  rw [←central_valuation pr pre] at high
  apply pay_window_prime pr live anchor short cut2 upper
  rw [value]
  exact budget.trans (Nat.add_le_add_right high _)

end Erdos396PowerShift

#print axioms Erdos396PowerShift.high_carries
#print axioms Erdos396PowerShift.valuation_anchor_residue
#print axioms Erdos396PowerShift.prime_paid_by_residue
