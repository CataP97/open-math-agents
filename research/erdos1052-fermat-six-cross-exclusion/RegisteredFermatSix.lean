import LayerCap

/-! Consequences of the concrete Fermat-six branch hypotheses. -/

namespace Erdos1052FermatSix

open Finset
open private factor_support from FermatSixBalance
open private binary_component_in_support from LayerCap

private theorem forbidden_successor {n r ell : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsmall : SmallSupport n) (hr : r ∈ n.primeFactors)
    (hprime : ell.Prime) (h2 : ell ≠ 2) (hlt : ell < 20699) (hnot : ell ∉ smallPrimes) :
    ¬ ell ∣ successor n r := fun h => hnot (hsmall ell hprime (factor_support hn hr hprime h2 h) hlt)

private theorem shift_of_residue {b e d ell : ℕ} (he : e % (2*d) = d)
    (hseed : ell ∣ b^d+1) : ell ∣ b^e+1 := by
  let k := e/(2*d)
  have hEq : e = d*(2*k+1) := calc
    _ = (2*d)*k+d := by
      have h := Nat.div_add_mod e (2*d)
      rw [he] at h
      exact h.symm
    _ = _ := by ring
  rw [hEq]
  exact shift_odd_multiple (Nat.odd_iff.mpr (by omega)) hseed

theorem Q_degree_obstructions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsmall : SmallSupport n) (hQ : Q ∈ n.primeFactors) (heven : Even (n.factorization Q)) :
    8 ∣ n.factorization Q ∧ n.factorization Q % 32 ≠ 16 ∧ n.factorization Q ≠ 40 := by
  let e := n.factorization Q
  have ex13 : e%4 ≠ 2 := fun h =>
    forbidden_successor hn hsmall hQ (by decide : Nat.Prime 13) (by decide) (by decide) (by decide)
      (shift_of_residue (d:=2) h (by decide +kernel : 13 ∣ Q^2+1))
  have ex17 : e%8 ≠ 4 := fun h =>
    forbidden_successor hn hsmall hQ (by decide : Nat.Prime 17) (by decide) (by decide) (by decide)
      (shift_of_residue (d:=4) h (by decide +kernel : 17 ∣ Q^4+1))
  have ex449 : e%32 ≠ 16 := fun h =>
    forbidden_successor hn hsmall hQ (by norm_num : Nat.Prime 449) (by decide) (by decide) (by decide)
      (shift_of_residue (d:=16) h (divisor_from_modular_certificate (bits:=6) (by decide +kernel) (by decide +kernel)))
  have ex401 : e ≠ 40 := fun h =>
    forbidden_successor hn hsmall hQ (by norm_num : Nat.Prime 401) (by decide) (by decide) (by decide)
      (by
        unfold successor
        change 401 ∣ Q^e+1
        rw [h]
        exact divisor_from_modular_certificate (bits:=6) (by decide +kernel) (by decide +kernel))
  obtain ⟨v,hv⟩ := heven
  change e = v+v at hv
  refine ⟨?_,ex449,ex401⟩
  rw [Nat.dvd_iff_mod_eq_zero]
  change e%8 = 0
  omega

private theorem simple_of_floor {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp2 : p≠2) (hpd : p ∣ n) (hlt : p < 25000)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (hFloor : ∀ r ∈ S, 25000 ≤ r) : n.factorization p = 1 := by
  have hlo := hp.factorization_pos_of_dvd hn.2.ne' hpd
  have hno : ¬ p^2 ∣ n := fun h => hlt.not_ge (hFloor p ((hS p).mpr ⟨hp,hp2,h⟩))
  have hi : ¬ 2 ≤ n.factorization p := fun h => hno ((hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h)
  exact le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hi)) hlo

/-- Quantitative restrictions under the hypotheses used by the registered
Fermat-six branch. The given residue of the binary exponent produces `m`. -/
theorem registered_constraints {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (hFloor : ∀ r ∈ S, 25000 ≤ r) (h3 : 3 ∣ n) (h5 : 5 ∣ n)
    (hSmall : SmallSupport n) (hP : P ∈ S) (hQ : Q ∣ n)
    (ha64 : padicValNat 2 n%128 = 64) (hcap : S.card ≤ 54)
    (hThin : (6001/6000:ℚ) < ∏ r ∈ S, (1+5/(r:ℚ))) :
    ∃ m : ℕ, Odd m ∧ padicValNat 2 n = 64*m ∧ Q∈S ∧ m.factorization Q ≤ 51 ∧
    (¬3 ∣ m) ∧ (¬13 ∣ m) ∧ (¬31 ∣ m) ∧ (¬23 ∣ m) ∧ (¬55 ∣ m) ∧
    8 ∣ n.factorization Q ∧
    n.factorization P = 1+m.factorization P+OutsideIntake n P ∧
    n.factorization Q = 1+m.factorization Q+OutsideIntake n Q ∧
    (OutsideIntake n Q = 0 → m.factorization Q ∈ ({7,23,31}:Finset ℕ)) := by
  let m := padicValNat 2 n/64
  have hm : Odd m := Nat.odd_iff.mpr (by dsimp only [m]; omega)
  have ha : padicValNat 2 n = 64*m := by dsimp only [m]; omega
  have ha' : n.factorization 2 = 64*m := (Nat.factorization_def n Nat.prime_two).trans ha
  have h3simple := simple_of_floor hn (by decide) (by decide) h3 (by decide) hS hFloor
  have h5simple := simple_of_floor hn (by decide) (by decide) h5 (by decide) hS hFloor
  have hPSupp : P ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨primeP,(dvd_pow_self P (by decide)).trans ((hS P).mp hP).2.2,hn.2.ne'⟩
  have hQSupp : Q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨primeQ,hQ,hn.2.ne'⟩
  have hqSeed : Q ∣ 2^(64*m)+1 := shift_odd_multiple hm (by decide +kernel)
  obtain ⟨hQS,hQeven⟩ := repeat_in_binary hn hm ha' h3simple h5simple hS
    primeQ (by decide) (by decide) hqSeed
  have hBound := exponent_Q_valuation_le_51 hn hm ha' h3simple h5simple hS hP hcap hThin
  obtain ⟨h3p,h13p,h31p,h23p,h55p⟩ := seed_forbidden_product hm
  have h2Supp := binary_component_in_support hm ha'
  have hExclude {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hlt : r<20699) (hnot : r ∉ smallPrimes) :
      ¬ r ∣ 2^(64*m)+1 := by
    simpa only [successor,ha'] using forbidden_successor hn hSmall h2Supp hr hr2 hlt hnot
  obtain ⟨h8,h16,h40⟩ := Q_degree_obstructions hn hSmall hQSupp hQeven
  obtain ⟨hPL,hQL⟩ := bilateral_seed_ledger hn hm ha' hSmall hPSupp hQSupp
  refine ⟨m,hm,ha,hQS,hBound,?_,?_,?_,?_,?_,h8,hPL,hQL,?_⟩
  · exact fun h => hExclude (by norm_num : Nat.Prime 769) (by decide) (by decide) (by decide) (h3p h)
  · exact fun h => hExclude (by norm_num : Nat.Prime 3329) (by decide) (by decide) (by decide) (h13p h)
  · exact fun h => hExclude (by norm_num : Nat.Prime 7937) (by decide) (by decide) (by decide) (h31p h)
  · exact fun h => hExclude (by norm_num : Nat.Prime 11777) (by decide) (by decide) (by decide) (h23p h)
  · exact fun h => hExclude (by norm_num : Nat.Prime 14081) (by decide) (by decide) (by decide) (h55p h)
  · intro hOutside
    have hmod := Nat.mod_eq_zero_of_dvd h8
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega

#print axioms Q_degree_obstructions
#print axioms registered_constraints

end Erdos1052FermatSix
