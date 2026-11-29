import FermatSevenOrders
import SimpleSources

/-! Exact small-prime and residue-mass constraints from the deep branch. -/

namespace Erdos1052FermatSeven

open Finset Erdos1052BinaryLayers
open Erdos1052FermatSix (shift_odd_multiple divisor_from_modular_certificate)
open Erdos1052Repeated17 (unique_supplier successor_supply)

def allowed : Finset ℕ := {2,3,5,7,19,31,223,607,3967,7933}

structure Branch (n : ℕ) (S : Finset ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  support : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n
  large : ∀ p∈S, 25000 ≤ p
  three : 3∣n
  five : 5∣n
  seven : 7∣n
  twoTwoThree : 223∣n
  whitelist : ∀ p, p.Prime → p∣n → p<20699 → p∈allowed
  residueMass : (∑ p∈S.filter (fun p => p%3=2), 1/(p:ℚ)) < 1/74991

private theorem simple_from_no_square {n p : ℕ} (hn : n≠0) (hp : p.Prime)
    (hD : p∣n) (hNo : ¬p^2∣n) : n.factorization p=1 := by
  have hLo := hp.factorization_pos_of_dvd hn hD
  have hHi : ¬ 2 ≤ n.factorization p := fun h => hNo ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  omega

theorem simple_below_cutoff {n p : ℕ} {S : Finset ℕ} (h : Branch n S)
    (hp : p.Prime) (hp2 : p≠2) (hpD : p∣n) (hp25 : p<25000) :
    n.factorization p=1 := by
  apply simple_from_no_square h.perfect.2.ne' hp hpD
  intro hSquare
  exact hp25.not_ge (h.large p ((h.support p).mpr ⟨hp,hp2,hSquare⟩))

theorem unavailable_small {n p : ℕ} {S : Finset ℕ} (h : Branch n S)
    (hp : p.Prime) (hLo : p<20699) (hNA : p∉allowed) : ¬p∣n :=
  fun hD => hNA (h.whitelist p hp hD hLo)

/-- A simple residue-two prime would compete with 5 for 3. The
reciprocal bound excludes repeated ones below the cutoff. -/
theorem unavailable_residue_two {n p : ℕ} {S : Finset ℕ} (h : Branch n S)
    (hp : p.Prime) (hp2 : p≠2) (hp5 : p≠5) (hR : p%3=2) (hBound : p ≤ 74991) : ¬p∣n := by
  intro hpN
  by_cases hRep : p^2∣n
  · have hpS := (h.support p).mpr ⟨hp,hp2,hRep⟩
    have hpM : p∈S.filter (fun q => q%3=2) := mem_filter.mpr ⟨hpS,hR⟩
    have hLo := Finset.single_le_sum (f:=fun q : ℕ => (1:ℚ)/(q:ℚ)) (fun _ _ => by positivity) hpM
    have hRec : (1:ℚ)/(74991:ℚ) ≤ 1/(p:ℚ) :=
      one_div_le_one_div_of_le (by exact_mod_cast hp.pos) (by exact_mod_cast hBound)
    exact h.residueMass.not_ge (hRec.trans hLo)
  · have hv := simple_from_no_square h.perfect.2.ne' hp hpN hRep
    have h3V := simple_below_cutoff h Nat.prime_three (by decide) h.three (by decide)
    have h5V := simple_below_cutoff h Nat.prime_five (by decide) h.five (by decide)
    have hpM := Nat.mem_primeFactors.mpr ⟨hp,hpN,h.perfect.2.ne'⟩
    have h5M : 5∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_five,h.five,h.perfect.2.ne'⟩
    have h3D : 3∣p+1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    exact hp5 (unique_supplier h.perfect Nat.prime_three (by decide) h3V hpM h5M
      (successor_supply hv h3D) (successor_supply h5V (by decide)))

theorem seed_supply {n m r : ℕ} {S : Finset ℕ} (h : Branch n S) (hm : Odd m)
    (ha : n.factorization 2=128*m) (hr : r.Prime) (hr2 : r≠2)
    (hD : r∣2^(128*m)+1) : r∣n := by
  have h2N : 2∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,ha]
    have := hm.pos
    positivity
  have hBin : r∣componentNext n 2 := by rwa [componentNext,ha,Nat.add_comm]
  exact component_support h.perfect h2N hr hr2 hBin

theorem fermat_seven_support {n m : ℕ} {S : Finset ℕ} (h : Branch n S) (hm : Odd m)
    (ha : n.factorization 2=128*m) : P∈n.primeFactors ∧ Q∈n.primeFactors := by
  have hProd : (2:ℕ)^128+1=P*Q := by norm_num [P,Q]
  have hPD : P∣2^128+1 := hProd ▸ dvd_mul_right _ _
  have hQD : Q∣2^128+1 := hProd ▸ dvd_mul_left _ _
  have hP := seed_supply h hm ha primeP (by decide) (shift_odd_multiple hm hPD)
  have hQ := seed_supply h hm ha primeQ (by decide) (shift_odd_multiple hm hQD)
  exact ⟨Nat.mem_primeFactors.mpr ⟨primeP,hP,h.perfect.2.ne'⟩,
    Nat.mem_primeFactors.mpr ⟨primeQ,hQ,h.perfect.2.ne'⟩⟩

theorem no_P_supplies_Q {n m : ℕ} {S : Finset ℕ} (h : Branch n S) (hm : Odd m)
    (ha : n.factorization 2=128*m) : ¬Q∣P^n.factorization P+1 := by
  intro hD
  have hSmall := P_into_Q_forces_15361 hD
  have hBad : 15361∣n := component_support h.perfect (fermat_seven_support h hm ha).1
    (by norm_num) (by decide) (by simpa only [componentNext,Nat.add_comm] using hSmall)
  exact unavailable_small h (by norm_num) (by decide) (by decide) hBad

#print axioms simple_below_cutoff
#print axioms unavailable_residue_two
#print axioms seed_supply
#print axioms fermat_seven_support
#print axioms no_P_supplies_Q

end Erdos1052FermatSeven
