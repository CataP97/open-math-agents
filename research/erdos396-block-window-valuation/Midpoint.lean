import PeerBlocks
import Mathlib

/-! The first remainder that contributes a given positive p-adic valuation. -/

namespace Erdos396Window

open Nat Erdos396PrimePowerBlocks

def midpoint (p e : ℕ) : ℕ := (p^e+1)/2

theorem midpoint_doubled {p : ℕ} (hp : p.Prime) (hp2 : p≠2) (e : ℕ) :
    2*midpoint p e = p^e+1 := by
  obtain ⟨u, hu⟩ := (hp.odd_of_ne_two hp2).pow (n:=e)
  unfold midpoint
  omega

theorem midpoint_inside {p e : ℕ} (hp : p.Prime) (hp2 : p≠2) (he : 0 < e) :
    midpoint p e < p^e := by
  have h := midpoint_doubled hp hp2 e
  have large := Nat.one_lt_pow he.ne' hp.one_lt
  omega

theorem below_midpoint {p e r : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (hr : r < midpoint p e) : 2*r < p^e := by
  have h := midpoint_doubled hp hp2 e
  omega

theorem midpoint_mono {p d e : ℕ} (hp : p.Prime) (de : d ≤ e) :
    midpoint p d ≤ midpoint p e := by
  unfold midpoint
  exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.pow_le_pow_right hp.pos de) 1)

theorem carry_lt_of_double_lt_power {p d r : ℕ} (hp : p.Prime)
    (hd : 0 < d) (below : 2*r < p^d) : padicValNat p r.centralBinom < d := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases zero : r=0
  · subst r
    simpa using hd
  · have cap := Nat.pow_factorization_choose_le (p:=p) (k:=r) (n:=2*r) (by omega)
    rw [←Nat.centralBinom_eq_two_mul_choose, Nat.factorization_def _ hp] at cap
    by_contra! hlarge
    exact (not_lt_of_ge ((Nat.pow_le_pow_right hp.pos hlarge).trans cap)) below

theorem block_remainder_carry_cap {p e r : ℕ} (hp : p.Prime) (hr : r < p^e) :
    padicValNat p r.centralBinom ≤ e := by
  have twice : 2*r < p^(e+1) := calc
    _ < 2*p^e := Nat.mul_lt_mul_of_pos_left hr (by decide)
    _ ≤ p*p^e := Nat.mul_le_mul_right _ hp.two_le
    _ = _ := (pow_succ' _ _).symm
  exact Nat.lt_succ_iff.mp (carry_lt_of_double_lt_power hp (by omega) twice)

theorem midpoint_exact {p d : ℕ} (hp : p.Prime) (hp2 : p≠2) (hd : 0 < d) :
    padicValNat p (midpoint p d).centralBinom = d := by
  let : Fact p.Prime := ⟨hp⟩
  have no : ¬p ∣ Nat.centralBinom 0 := by simpa using hp.not_dvd_one
  have hi := (first_paid_offset hp hp2 hd 0 no).1
  have dvd : p^d ∣ (midpoint p d).centralBinom := by
    simpa [midpoint] using hi
  exact le_antisymm (block_remainder_carry_cap hp (midpoint_inside hp hp2 hd))
    ((padicValNat_dvd_iff_le (Nat.centralBinom_ne_zero _)).mp dvd)

end Erdos396Window

#print axioms Erdos396Window.carry_lt_of_double_lt_power
#print axioms Erdos396Window.block_remainder_carry_cap
#print axioms Erdos396Window.midpoint_exact
