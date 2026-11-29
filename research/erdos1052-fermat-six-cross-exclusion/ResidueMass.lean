import RegisteredFermatSix

/-! Further exclusions from the reciprocal mass of the residue-two support. -/

namespace Erdos1052FermatSix

open Finset
open private factor_support from FermatSixBalance
open private binary_component_in_support from LayerCap
open private simple_of_floor shift_of_residue from RegisteredFermatSix

/-- A single small residue-two supplier would exceed the allowed mass. -/
theorem excludes_by_residue_mass {n r ell : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hr : r ∈ n.primeFactors)
    (h3 : n.factorization 3 = 1) (h5 : n.factorization 5 = 1)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hMass : (∑ q ∈ S.filter (fun q => q%3=2), 1/(q:ℚ)) < 1/74991)
    (hell : ell.Prime) (hell3 : ell%3=2) (hellL : 5<ell) (hellU : ell≤74991) :
    ¬ ell ∣ successor n r := by
  intro hd
  have hellN := factor_support hn hr hell (by omega) hd
  have hIn := (residue_two_repeated hn h3 h5 hS hell hell3 hellL hellN).1
  have hMem : ell ∈ S.filter (fun q => q%3=2) := Finset.mem_filter.mpr ⟨hIn,hell3⟩
  have hterm := Finset.single_le_sum (f:=fun q : ℕ => 1/(q:ℚ)) (by intros; positivity) hMem
  have hU : (ell:ℚ) ≤ 74991 := by exact_mod_cast hellU
  have hL : 0 < (ell:ℚ) := by exact_mod_cast hell.pos
  have hfrac : (1/74991:ℚ) ≤ 1/(ell:ℚ) := div_le_div_of_nonneg_left (by norm_num) hL hU
  exact hMass.not_ge (hfrac.trans hterm)

/-- Additional binary seed exclusions, and a shared excluded dyadic level
for both forced Fermat factors' odd successors. -/
theorem additional_mass_exclusions {n m : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hm : Odd m) (ha : n.factorization 2 = 64*m)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (hFloor : ∀ p ∈ S, 25000 ≤ p)
    (hMass : (∑ q ∈ S.filter (fun q => q%3=2), 1/(q:ℚ)) < 1/74991)
    (hPM : P ∈ n.primeFactors) (hQM : Q ∈ n.primeFactors) :
    (¬91 ∣ m) ∧ (¬157 ∣ m) ∧ (¬181 ∣ m) ∧ (¬223 ∣ m) ∧ (¬235 ∣ m) ∧
    n.factorization P % 32768 ≠ 16384 ∧ n.factorization Q % 32768 ≠ 16384 := by
  have h3simple := simple_of_floor hn (by decide) (by decide) h3 (by decide) hS hFloor
  have h5simple := simple_of_floor hn (by decide) (by decide) h5 (by decide) hS hFloor
  have ban {r ell : ℕ} (hr : r ∈ n.primeFactors) (hp : ell.Prime) (hmod : ell%3=2)
      (hL : 5<ell) (hU : ell≤74991) :=
    excludes_by_residue_mass hn hr h3simple h5simple hS hMass hp hmod hL hU
  have h2 := binary_component_in_support hm ha
  have bin {d ell : ℕ} (hp : ell.Prime) (hmod : ell%3=2) (hL : 5<ell) (hU : ell≤74991)
      (hd : ell ∣ 2^(64*d)+1) : ¬ d ∣ m := by
    intro h
    obtain ⟨v,hv⟩ := h
    have hOdd : Odd (d*v) := hv ▸ hm
    have hDvd : ell ∣ 2^(64*m)+1 := by
      rw [hv,←mul_assoc]
      exact shift_odd_multiple (Nat.Odd.of_mul_right hOdd) hd
    exact ban h2 hp hmod hL hU (by simpa only [successor,ha] using hDvd)
  refine ⟨bin (by norm_num : Nat.Prime 23297) (by decide) (by decide) (by decide) ?_,
    bin (by norm_num : Nat.Prime 40193) (by decide) (by decide) (by decide) ?_,
    bin (by norm_num : Nat.Prime 46337) (by decide) (by decide) (by decide) ?_,
    bin (by norm_num : Nat.Prime 57089) (by decide) (by decide) (by decide) ?_,
    bin (by norm_num : Nat.Prime 60161) (by decide) (by decide) (by decide) ?_,?_,?_⟩
  · exact divisor_from_modular_certificate (bits:=16) (by decide +kernel) (by decide +kernel)
  · exact divisor_from_modular_certificate (bits:=16) (by decide +kernel) (by decide +kernel)
  · exact divisor_from_modular_certificate (bits:=16) (by decide +kernel) (by decide +kernel)
  · exact divisor_from_modular_certificate (bits:=16) (by decide +kernel) (by decide +kernel)
  · exact divisor_from_modular_certificate (bits:=16) (by decide +kernel) (by decide +kernel)
  · intro he
    exact ban hPM (by norm_num : Nat.Prime 65537) (by decide) (by decide) (by decide)
      (shift_of_residue (d:=16384) he
        (divisor_from_modular_certificate (bits:=16) (by decide +kernel) (by decide +kernel)))
  · intro he
    exact ban hQM (by norm_num : Nat.Prime 65537) (by decide) (by decide) (by decide)
      (shift_of_residue (d:=16384) he
        (divisor_from_modular_certificate (bits:=16) (by decide +kernel) (by decide +kernel)))

#print axioms excludes_by_residue_mass
#print axioms additional_mass_exclusions

end Erdos1052FermatSix
