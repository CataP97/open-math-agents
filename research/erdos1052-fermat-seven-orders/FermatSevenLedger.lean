import RegisteredBranch
import FermatSixBalance

/-! Exact directional valuations for the seventh Fermat pair. -/

namespace Erdos1052FermatSeven

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

open Finset Erdos1052BinaryLayers Erdos1052Pocklington
open private factorization_of_distinct_pair from FermatSixBalance
open private simple_from_no_square from RegisteredBranch
open private cast_divides_succ from CrossExclusion

private theorem lift_successor {p b k : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (hk : Odd k) (hB : (b+1).factorization p=1) :
    (b^k+1).factorization p=1+k.factorization p := by
  have hD : p∣b+1 := Nat.dvd_of_factorization_pos (by omega)
  have hNo : ¬p∣b := fun hd => hp.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr hD)
  let : Fact p.Prime := ⟨hp⟩
  have h := padicValNat.pow_add_pow (x:=b) (y:=1) (hp.odd_of_ne_two hp2) hD hNo hk
  simpa only [one_pow,←Nat.factorization_def _ hp,hB] using h

theorem binary_valuations {m : ℕ} (hm : Odd m) :
    (2^(128*m)+1).factorization P=1+m.factorization P ∧
      (2^(128*m)+1).factorization Q=1+m.factorization Q := by
  have ⟨hP,hQ⟩ := factorization_of_distinct_pair primeP primeQ (by decide)
    (show (2:ℕ)^128+1=P*Q by decide +kernel)
  have hp := lift_successor primeP (by decide) hm hP
  have hq := lift_successor primeQ (by decide) hm hQ
  rw [←pow_mul] at hp hq
  exact ⟨hp,hq⟩

private theorem Q_half_valuation : (Q^29824794563748608+1).factorization P=1 := by
  have hD : P∣Q^29824794563748608+1 := cast_divides_succ.mpr half_Q_mod_P
  have hNotPow : ¬P^2∣Q^29824794563748608+1 := by
    intro h
    have hz := (ZMod.natCast_eq_zero_iff (Q^29824794563748608+1) (P^2)).mpr h
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one] at hz
    have hMod := pow_eq_of_modularPow (n:=P^2) (a:=Q) (exponent:=29824794563748608)
      (bits:=55) (residue:=2397820639685083016399785074915777)
      (by decide +kernel) (by decide +kernel)
    rw [hMod] at hz
    exact (by decide +kernel :
      ((2397820639685083016399785074915777:ℕ):ZMod (P^2))+1≠0) hz
  have hnz (b e : ℕ) : b^e+1≠0 := Nat.succ_ne_zero _
  exact simple_from_no_square (hnz Q 29824794563748608) primeP hD hNotPow

/-- When the reverse cross-transfer occurs, its valuation is exactly one
plus the valuation of the exponent. -/
theorem reverse_cross_valuation (e : ℕ) :
    (Q^e+1).factorization P = if P∣Q^e+1 then 1+e.factorization P else 0 := by
  by_cases h : P∣Q^e+1
  · rw [if_pos h]
    obtain ⟨k,hk,rfl⟩ := Q_into_P_iff.mp h
    have hLift := lift_successor primeP (by decide) hk Q_half_valuation
    rw [←pow_mul] at hLift
    rw [hLift,Nat.factorization_mul (by decide) hk.pos.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide +kernel : ¬P∣29824794563748608),zero_add]
  · rw [if_neg h,Nat.factorization_eq_zero_of_not_dvd h]

def OutsideIntake (n p : ℕ) : ℕ :=
  ∑ r∈((n.primeFactors.erase 2).erase P).erase Q, (componentNext n r).factorization p

private theorem no_self_supply {n p : ℕ} (hp : p.Prime) (hpN : p∈n.primeFactors) :
    ¬p∣componentNext n p := by
  have hv : n.factorization p≠0 := by
    rwa [←Nat.support_factorization,Finsupp.mem_support_iff] at hpN
  intro h
  unfold componentNext at h
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow_self p hv)).mpr
    (by simpa only [Nat.add_comm] using h))

private theorem pair_ledger {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp2 : p≠2) (h2 : 2∈n.primeFactors)
    (hP : P∈n.primeFactors) (hQ : Q∈n.primeFactors) :
    n.factorization p = (componentNext n 2).factorization p+(componentNext n P).factorization p+
      (componentNext n Q).factorization p+OutsideIntake n p := by
  have h := valuation_ledger hn hp hp2
  have hpE : P∈n.primeFactors.erase 2 := mem_erase.mpr ⟨by decide,hP⟩
  have hqE : Q∈(n.primeFactors.erase 2).erase P :=
    mem_erase.mpr ⟨by decide,mem_erase.mpr ⟨by decide,hQ⟩⟩
  rw [←Finset.add_sum_erase _ _ h2,←Finset.add_sum_erase _ _ hpE,←Finset.add_sum_erase _ _ hqE] at h
  unfold OutsideIntake
  omega

/-- The Q ledger has only binary and outside supply. The P ledger
retains precisely the conditional contribution from Q. -/
theorem directional_ledger {n m : ℕ} {S : Finset ℕ} (h : Branch n S) (hm : Odd m)
    (ha : n.factorization 2=128*m) :
    n.factorization Q=1+m.factorization Q+OutsideIntake n Q ∧
      n.factorization P=1+m.factorization P+
        (if P∣Q^n.factorization Q+1 then 1+(n.factorization Q).factorization P else 0)+
        OutsideIntake n P := by
  have ⟨hpN,hqN⟩ := fermat_seven_support h hm ha
  have h2N : 2∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,ha]
    have := hm.pos
    positivity
  have hBin : componentNext n 2=2^(128*m)+1 := by rw [componentNext,ha,Nat.add_comm]
  have ⟨hPv,hQv⟩ := binary_valuations hm
  have hP := pair_ledger h.perfect primeP (by decide) h2N hpN hqN
  have hQ := pair_ledger h.perfect primeQ (by decide) h2N hpN hqN
  have hNo : ¬Q∣componentNext n P := by
    simpa only [componentNext,Nat.add_comm] using no_P_supplies_Q h hm ha
  have hCross : (componentNext n Q).factorization P =
      if P∣Q^n.factorization Q+1 then 1+(n.factorization Q).factorization P else 0 := by
    unfold componentNext
    rw [Nat.add_comm]
    exact reverse_cross_valuation _
  rw [hBin,hPv,Nat.factorization_eq_zero_of_not_dvd (no_self_supply primeP hpN),add_zero,hCross] at hP
  rw [hBin,hQv,Nat.factorization_eq_zero_of_not_dvd hNo,
    Nat.factorization_eq_zero_of_not_dvd (no_self_supply primeQ hqN),add_zero,add_zero] at hQ
  exact ⟨hQ,hP⟩

/-- Any reverse transfer entails a large combined contribution to Q
from the binary index and the components outside the pair. -/
theorem reverse_intake_threshold {n m : ℕ} {S : Finset ℕ} (h : Branch n S) (hm : Odd m)
    (ha : n.factorization 2=128*m) (hCross : P∣Q^n.factorization Q+1) :
    29824794563748607 ≤ m.factorization Q+OutsideIntake n Q := by
  obtain ⟨k,hk,hE⟩ := Q_into_P_iff.mp hCross
  have hMin : 29824794563748608 ≤ 29824794563748608*k :=
    Nat.le_mul_of_pos_right _ hk.pos
  have hQ := (directional_ledger h hm ha).1
  omega

#print axioms binary_valuations
#print axioms Q_half_valuation
#print axioms reverse_cross_valuation
#print axioms directional_ledger
#print axioms reverse_intake_threshold

end Erdos1052FermatSeven
