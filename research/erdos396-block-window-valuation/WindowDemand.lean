import PeerBlocks
import Mathlib

/-! Compute the required valuation before checking a whole descending window. -/

namespace Erdos396Window

open Nat Erdos396PrimePowerBlocks

private theorem quotient_le_of_block_le {P u r v s : ℕ} (hr : r < P)
    (le : P*v+s ≤ P*u+r) : v ≤ u := by
  by_contra! bigger
  have l := Nat.mul_le_mul_left P (Nat.succ_le_of_lt bigger)
  rw [Nat.mul_succ] at l
  omega

private theorem factorial_demand {p n w : ℕ} [Fact p.Prime] (hw : w ≤ n) :
    padicValNat p (n-w).factorial + padicValNat p (n.descFactorial w) =
      padicValNat p n.factorial := by
  have eq := congrArg (padicValNat p) (Nat.factorial_mul_descFactorial hw)
  rwa [padicValNat.mul (Nat.factorial_ne_zero _) ((Nat.descFactorial_pos.mpr hw).ne')] at eq

theorem prime_power_factorial_coefficient {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p-1)*padicValNat p (p^e).factorial = p^e-1 := by
  let : Fact p.Prime := ⟨hp⟩
  induction e with
  | zero => simp
  | succ e ih =>
    have p1 := hp.one_lt
    have pe : 0 < p^e := pow_pos hp.pos _
    rw [pow_succ', padicValNat_factorial_mul, Nat.mul_add, ih]
    have hProd : (p-1)*p^e+1+(p^e-1) = p*p^e := by
      have eq : (p-1+1)*p^e=p*p^e := by rw [Nat.sub_add_cancel hp.one_lt.le]
      rw [Nat.add_mul, one_mul] at eq
      omega
    omega

/-- The demand in a window whose endpoints have known prime-power block coordinates. -/
theorem desc_factorial_block {p e n w u r v s : ℕ} (hp : p.Prime)
    (hw : w ≤ n) (hr : r < p^e) (hs : s < p^e)
    (finish : n = p^e*u+r) (start : n-w = p^e*v+s) :
    padicValNat p (n.descFactorial w) + padicValNat p s.factorial =
      (u-v)*padicValNat p (p^e).factorial + padicValNat p (u.descFactorial (u-v)) +
        padicValNat p r.factorial := by
  let : Fact p.Prime := ⟨hp⟩
  have vu : v ≤ u := quotient_le_of_block_le hr (by rw [←start, ←finish]; exact Nat.sub_le _ _)
  have fv := factorial_block (p:=p) e v s hs
  have fu := factorial_block (p:=p) e u r hr
  rw [←start] at fv
  rw [←finish] at fu
  have nw := factorial_demand (p:=p) hw
  have hdiff : u-v ≤ u := Nat.sub_le .. 
  have uv := factorial_demand (p:=p) hdiff
  rw [Nat.sub_sub_self vu] at uv
  have split : (u-v)*padicValNat p (p^e).factorial + v*padicValNat p (p^e).factorial =
      u*padicValNat p (p^e).factorial := by rw [←Nat.add_mul,Nat.sub_add_cancel vu]
  omega

/-- The full p-part of the window is paid exactly when the compressed demand
fits the compressed supply. This includes windows spanning several blocks. -/
theorem compressed_window_test {p e n w u r v s : ℕ} (hp : p.Prime)
    (hw : w ≤ n) (hr : r < p^e) (hs : s < p^e)
    (finish : n = p^e*u+r) (start : n-w = p^e*v+s) :
    p^(padicValNat p (n.descFactorial w)) ∣ n.centralBinom ↔
      (u-v)*padicValNat p (p^e).factorial + padicValNat p (u.descFactorial (u-v)) +
        padicValNat p r.factorial ≤ padicValNat p s.factorial +
        padicValNat p u.centralBinom + padicValNat p r.centralBinom +
        (if p^e ≤ 2*r then padicValNat p (2*u+1) else 0) := by
  let : Fact p.Prime := ⟨hp⟩
  have obligation := desc_factorial_block hp hw hr hs finish start
  have supplied := central_binom_block hp e u r hr
  rw [←finish] at supplied
  rw [padicValNat_dvd_iff_le (Nat.centralBinom_ne_zero _), supplied]
  omega

end Erdos396Window

#print axioms Erdos396Window.prime_power_factorial_coefficient
#print axioms Erdos396Window.desc_factorial_block
#print axioms Erdos396Window.compressed_window_test
