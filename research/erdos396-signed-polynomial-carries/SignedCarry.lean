import PowerShift
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

/-! A balanced signed representative detects the carry at a single cut. -/

namespace Erdos396SignedCarry
open Finset

theorem one_cut {n b : ℕ} {r q : ℤ} (bpos : 0<b)
    (fit : -(b:ℤ)<2*r ∧ 2*r<(b:ℤ))
    (repr : (n:ℤ)=r+(b:ℤ)*q) :
    b ≤ n%b+n%b ↔ r<0 := by
  have bp : (0:ℤ)<b := by exact_mod_cast bpos
  have rem : ((n%b:ℕ):ℤ)=r%(b:ℤ) := by
    rw [Int.natCast_mod,repr,Int.add_mul_emod_self_left]
  by_cases neg : r<0
  · have within : 0≤r+(b:ℤ) ∧ r+(b:ℤ)<(b:ℤ) := by omega
    have equal : (r+(b:ℤ))%(b:ℤ)=r%(b:ℤ) := by simp
    rw [←equal,Int.emod_eq_of_lt within.1 within.2] at rem
    have support : (b:ℤ) ≤ ((n%b:ℕ):ℤ)+((n%b:ℕ):ℤ) := by omega
    exact ⟨fun _ => neg,fun _ => by exact_mod_cast support⟩
  · have within : 0≤r ∧ r<(b:ℤ) := by omega
    rw [Int.emod_eq_of_lt within.1 within.2] at rem
    constructor
    · intro h
      have demand : (b:ℤ) ≤ ((n%b:ℕ):ℤ)+((n%b:ℕ):ℤ) := by exact_mod_cast h
      omega
    · exact fun contradiction => (neg contradiction).elim

theorem valuation_eq_negative_cuts {p n levels : ℕ} (pr : p.Prime)
    (upper : n+n<p^levels) (residue : ℕ→ℤ)
    (checked : ∀ j∈Ico 1 levels,
      -((p^j:ℕ):ℤ)<2*residue j ∧ 2*residue j<((p^j:ℕ):ℤ) ∧
        ∃ t : ℤ,(n:ℤ)=residue j+((p^j:ℕ):ℤ)*t) :
    n.centralBinom.factorization p=((Ico 1 levels).filter fun j => residue j<0).card := by
  rw [Erdos396PowerShift.central_valuation pr upper]
  change ((Ico 1 levels).filter (fun j => p^j ≤ n%p^j+n%p^j)).card =
    ((Ico 1 levels).filter (fun j => residue j<0)).card
  congr 1
  apply Finset.filter_congr
  intro j hj
  obtain ⟨lo,hi,t,eq⟩ := checked j hj
  exact one_cut (pow_pos pr.pos j) ⟨lo,hi⟩ eq

end Erdos396SignedCarry

#print axioms Erdos396SignedCarry.one_cut
#print axioms Erdos396SignedCarry.valuation_eq_negative_cuts
