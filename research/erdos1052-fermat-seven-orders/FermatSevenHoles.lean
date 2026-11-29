import RegisteredBranch

/-! Congruence restrictions in the seventh Fermat stratum. -/

namespace Erdos1052FermatSeven

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

open Finset Erdos1052BinaryLayers
open Erdos1052FermatSix (shift_odd_multiple divisor_from_modular_certificate)
open Erdos1052Repeated17 (unique_supplier successor_supply)

private theorem avoids_half_period {n p r d : ℕ} {S : Finset ℕ} (h : Branch n S)
    (hpN : p∈n.primeFactors) (hr : r.Prime) (hr2 : r≠2) (hForbidden : ¬r∣n)
    (hAt : r∣p^d+1) : n.factorization p%(2*d)≠d := by
  intro he
  let e := n.factorization p
  let k := e/(2*d)
  have eq : (2*d)*k+d=e := by
    have hdiv := Nat.div_add_mod e (2*d)
    change (2*d)*k+e%(2*d)=e at hdiv
    rwa [he] at hdiv
  have hE : e=d*(2*k+1) := by rw [←eq]; ring
  have hD : r∣p^e+1 := by
    rw [hE]
    exact shift_odd_multiple (by exact ⟨k,rfl⟩) hAt
  exact hForbidden (component_support h.perfect hpN hr hr2
    (by simpa only [componentNext,Nat.add_comm] using hD))

private theorem avoid_small_half_period {n p r d : ℕ} {S : Finset ℕ} (h : Branch n S)
    (hpN : p∈n.primeFactors) (hr : r.Prime) (hr2 : r≠2) (hrLo : r<20699)
    (hrNA : r∉allowed) (hAt : r∣p^d+1) : n.factorization p%(2*d)≠d :=
  avoids_half_period h hpN hr hr2 (unavailable_small h hr hrLo hrNA) hAt

private theorem forbidden_65537 {n : ℕ} {S : Finset ℕ} (h : Branch n S) : ¬65537∣n :=
  unavailable_residue_two h (by norm_num) (by decide) (by decide) (by decide) (by decide)

private theorem Q_even {n : ℕ} {S : Finset ℕ} (h : Branch n S) (hQN : Q∈n.primeFactors) :
    n.factorization Q%2≠1 := by
  intro he
  have ho : Odd (n.factorization Q) := Nat.odd_iff.mpr he
  have hQ7 : 7∣Q^n.factorization Q+1 := by
    simpa only [one_mul] using
      shift_odd_multiple ho (show 7∣Q^1+1 by norm_num [Q])
  have hv7 := simple_below_cutoff h (by norm_num : Nat.Prime 7) (by decide) h.seven (by decide)
  have hv223 := simple_below_cutoff h (by norm_num : Nat.Prime 223)
    (by decide) h.twoTwoThree (by decide)
  have h223N : 223∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by norm_num,h.twoTwoThree,h.perfect.2.ne'⟩
  exact (by decide : Q≠223) (unique_supplier h.perfect (by norm_num : Nat.Prime 7) (by decide)
    hv7 hQN h223N (by simpa only [componentNext,Nat.add_comm] using hQ7)
    (successor_supply hv223 (by decide)))

theorem P_exponent_holes {n m : ℕ} {S : Finset ℕ} (h : Branch n S) (hm : Odd m)
    (ha : n.factorization 2=128*m) :
    16∣n.factorization P ∧ n.factorization P%128≠64 ∧ n.factorization P%256≠128 ∧
      n.factorization P%4096≠2048 ∧ n.factorization P%65536≠32768 := by
  have hp := (fermat_seven_support h hm ha).1
  have low {r d : ℕ} (hr : r.Prime) (hr2 : r≠2) (hrLo : r<20699) (hrN : r∉allowed)
      (hd : r∣P^d+1) := avoid_small_half_period h hp hr hr2 hrLo hrN hd
  have h0 : n.factorization P%2≠1 :=
    low (d:=1) (by norm_num : Nat.Prime 733) (by decide) (by decide) (by decide)
      (by norm_num [P] : 733∣P^(1:ℕ)+1)
  have h1 : n.factorization P%4≠2 :=
    low (d:=2) (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide)
      (divisor_from_modular_certificate (b:=P) (e:=2) (bits:=2) (by decide +kernel) (by decide +kernel))
  have h2 : n.factorization P%8≠4 :=
    low (d:=4) (by norm_num : Nat.Prime 97) (by decide) (by decide) (by decide)
      (divisor_from_modular_certificate (b:=P) (e:=4) (bits:=3) (by decide +kernel) (by decide +kernel))
  have h3 : n.factorization P%16≠8 :=
    low (d:=8) (by norm_num : Nat.Prime 113) (by decide) (by decide) (by decide)
      (divisor_from_modular_certificate (b:=P) (e:=8) (bits:=4) (by decide +kernel) (by decide +kernel))
  refine ⟨Nat.dvd_iff_mod_eq_zero.mpr (by omega),?_,?_,?_,?_⟩
  · exact low (d:=64) (by norm_num : Nat.Prime 1409) (by decide) (by decide) (by decide)
      (divisor_from_modular_certificate (b:=P) (e:=64) (bits:=7) (by decide +kernel) (by decide +kernel))
  · exact low (d:=128) (by norm_num : Nat.Prime 257) (by decide) (by decide) (by decide)
      (divisor_from_modular_certificate (b:=P) (e:=128) (bits:=8) (by decide +kernel) (by decide +kernel))
  · exact low (d:=2048) (by norm_num : Nat.Prime 12289) (by decide) (by decide) (by decide)
      (divisor_from_modular_certificate (b:=P) (e:=2048) (bits:=12) (by decide +kernel) (by decide +kernel))
  · exact avoids_half_period (d:=32768) h hp (by norm_num : Nat.Prime 65537) (by decide) (forbidden_65537 h)
      (divisor_from_modular_certificate (b:=P) (e:=32768) (bits:=16) (by decide +kernel) (by decide +kernel))

theorem Q_exponent_holes {n m : ℕ} {S : Finset ℕ} (h : Branch n S) (hm : Odd m)
    (ha : n.factorization 2=128*m) :
    8∣n.factorization Q ∧ n.factorization Q%64≠32 ∧ n.factorization Q%128≠64 ∧
      n.factorization Q%256≠128 ∧ n.factorization Q%1024≠512 ∧ n.factorization Q%65536≠32768 := by
  have hq := (fermat_seven_support h hm ha).2
  have low {r d : ℕ} (hr : r.Prime) (hr2 : r≠2) (hrLo : r<20699) (hrN : r∉allowed)
      (hd : r∣Q^d+1) := avoid_small_half_period h hq hr hr2 hrLo hrN hd
  have h0 := Q_even h hq
  have h1 : n.factorization Q%4≠2 :=
    low (d:=2) (by norm_num : Nat.Prime 277) (by decide) (by decide) (by decide)
      (divisor_from_modular_certificate (b:=Q) (e:=2) (bits:=2) (by decide +kernel) (by decide +kernel))
  have h2 : n.factorization Q%8≠4 :=
    low (d:=4) (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide)
      (divisor_from_modular_certificate (b:=Q) (e:=4) (bits:=3) (by decide +kernel) (by decide +kernel))
  refine ⟨Nat.dvd_iff_mod_eq_zero.mpr (by omega),?_,?_,?_,?_,?_⟩
  · exact low (d:=32) (by norm_num : Nat.Prime 11329) (by decide) (by decide) (by decide)
      (divisor_from_modular_certificate (b:=Q) (e:=32) (bits:=6) (by decide +kernel) (by decide +kernel))
  · exact low (d:=64) (by norm_num : Nat.Prime 769) (by decide) (by decide) (by decide)
      (divisor_from_modular_certificate (b:=Q) (e:=64) (bits:=7) (by decide +kernel) (by decide +kernel))
  · exact low (d:=128) (by norm_num : Nat.Prime 257) (by decide) (by decide) (by decide)
      (divisor_from_modular_certificate (b:=Q) (e:=128) (bits:=8) (by decide +kernel) (by decide +kernel))
  · exact low (d:=512) (by norm_num : Nat.Prime 13313) (by decide) (by decide) (by decide)
      (divisor_from_modular_certificate (b:=Q) (e:=512) (bits:=10) (by decide +kernel) (by decide +kernel))
  · exact avoids_half_period (d:=32768) h hq (by norm_num : Nat.Prime 65537) (by decide) (forbidden_65537 h)
      (divisor_from_modular_certificate (b:=Q) (e:=32768) (bits:=16) (by decide +kernel) (by decide +kernel))

private theorem forbidden_index {n m r d : ℕ} {S : Finset ℕ} (h : Branch n S) (hm : Odd m)
    (ha : n.factorization 2=128*m) (hr : r.Prime) (hr2 : r≠2) (hnr : ¬r∣n)
    (hD : r∣2^(128*d)+1) : ¬d∣m := by
  rintro ⟨j,hj⟩
  have hjO := Nat.Odd.of_mul_right (show Odd (d*j) from hj ▸ hm)
  have hSeed : r∣2^(128*m)+1 := by
    rw [hj,←mul_assoc]
    exact shift_odd_multiple hjO hD
  exact hnr (seed_supply h hm ha hr hr2 hSeed)

theorem binary_index_holes {n m : ℕ} {S : Finset ℕ} (h : Branch n S) (hm : Odd m)
    (ha : n.factorization 2=128*m) :
    ¬7∣m ∧ ¬9∣m ∧ ¬15∣m ∧ ¬19∣m ∧ ¬71∣m ∧ ¬89∣m ∧ ¬101∣m := by
  have small {r d : ℕ} (hr : r.Prime) (hr2 : r≠2) (hrLo : r<20699) (hrN : r∉allowed)
      (hd : r∣2^(128*d)+1) := forbidden_index h hm ha hr hr2 (unavailable_small h hr hrLo hrN) hd
  have mass {r d : ℕ} (hr : r.Prime) (hr2 : r≠2) (hr5 : r≠5) (hr3 : r%3=2) (hr74 : r ≤ 74991)
      (hd : r∣2^(128*d)+1) :=
    forbidden_index h hm ha hr hr2 (unavailable_residue_two h hr hr2 hr5 hr3 hr74) hd
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact small (by norm_num : Nat.Prime 10753) (by decide) (by decide) (by decide)
      (divisor_from_modular_certificate (bits:=14) (by decide +kernel) (by decide +kernel))
  · exact small (by norm_num : Nat.Prime 18433) (by decide) (by decide) (by decide)
      (divisor_from_modular_certificate (bits:=14) (by decide +kernel) (by decide +kernel))
  · exact small (by norm_num : Nat.Prime 7681) (by decide) (by decide) (by decide)
      (divisor_from_modular_certificate (bits:=14) (by decide +kernel) (by decide +kernel))
  · exact small (by norm_num : Nat.Prime 19457) (by decide) (by decide) (by decide)
      (divisor_from_modular_certificate (bits:=14) (by decide +kernel) (by decide +kernel))
  · exact mass (by norm_num : Nat.Prime 36353) (by decide) (by decide) (by decide) (by decide)
      (divisor_from_modular_certificate (bits:=14) (by decide +kernel) (by decide +kernel))
  · exact mass (by norm_num : Nat.Prime 45569) (by decide) (by decide) (by decide) (by decide)
      (divisor_from_modular_certificate (bits:=14) (by decide +kernel) (by decide +kernel))
  · exact mass (by norm_num : Nat.Prime 51713) (by decide) (by decide) (by decide) (by decide)
      (divisor_from_modular_certificate (bits:=14) (by decide +kernel) (by decide +kernel))

#print axioms P_exponent_holes
#print axioms Q_exponent_holes
#print axioms binary_index_holes

end Erdos1052FermatSeven
