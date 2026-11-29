import CyclotomicResidues
import Mathlib.Tactic.NormNum.Prime

/-! A concrete kernel-checked witness from the extended exponent sieve. -/

namespace Erdos1052CoreFiveResidues

private theorem square_residue {modulus exponent value next : ℕ}
    (h : 2^exponent ≡ value [MOD modulus])
    (hSquare : value*value ≡ next [MOD modulus]) :
    2^(exponent+exponent) ≡ next [MOD modulus] := by
  rw [pow_add]
  exact (h.mul h).trans hSquare

private theorem square_and_double_residue {modulus exponent value next : ℕ}
    (h : 2^exponent ≡ value [MOD modulus])
    (hSquare : value*value*2 ≡ next [MOD modulus]) :
    2^(exponent+exponent+1) ≡ next [MOD modulus] := by
  rw [pow_add, pow_add, pow_one]
  exact ((h.mul h).mul (Nat.ModEq.refl 2)).trans hSquare

theorem seed_divisor_for_4007 : 32057 ∣ seedBlock 4007 := by
  have h0 : 2^0 ≡ 1 [MOD 32057] := by decide
  have h1 : 2^1 ≡ 2 [MOD 32057] := by
    simpa only [show 0+0+1 = 1 by decide] using
      (square_and_double_residue (next := 2) h0 (by decide))
  have h2 : 2^3 ≡ 8 [MOD 32057] := by
    simpa only [show 1+1+1 = 3 by decide] using
      (square_and_double_residue (next := 8) h1 (by decide))
  have h3 : 2^7 ≡ 128 [MOD 32057] := by
    simpa only [show 3+3+1 = 7 by decide] using
      (square_and_double_residue (next := 128) h2 (by decide))
  have h4 : 2^15 ≡ 711 [MOD 32057] := by
    simpa only [show 7+7+1 = 15 by decide] using
      (square_and_double_residue (next := 711) h3 (by decide))
  have h5 : 2^31 ≡ 17275 [MOD 32057] := by
    simpa only [show 15+15+1 = 31 by decide] using
      (square_and_double_residue (next := 17275) h4 (by decide))
  have h6 : 2^62 ≡ 7012 [MOD 32057] := by
    simpa only [show 31+31 = 62 by decide] using
      (square_residue (next := 7012) h5 (by decide))
  have h7 : 2^125 ≡ 17469 [MOD 32057] := by
    simpa only [show 62+62+1 = 125 by decide] using
      (square_and_double_residue (next := 17469) h6 (by decide))
  have h8 : 2^250 ≡ 15378 [MOD 32057] := by
    simpa only [show 125+125 = 250 by decide] using
      (square_residue (next := 15378) h7 (by decide))
  have h9 : 2^500 ≡ 30452 [MOD 32057] := by
    simpa only [show 250+250 = 500 by decide] using
      (square_residue (next := 30452) h8 (by decide))
  have h10 : 2^1001 ≡ 22930 [MOD 32057] := by
    simpa only [show 500+500+1 = 1001 by decide] using
      (square_and_double_residue (next := 22930) h9 (by decide))
  have h11 : 2^2003 ≡ 4029 [MOD 32057] := by
    simpa only [show 1001+1001+1 = 2003 by decide] using
      (square_and_double_residue (next := 4029) h10 (by decide))
  have h12 : 2^4007 ≡ 23998 [MOD 32057] := by
    simpa only [show 2003+2003+1 = 4007 by decide] using
      (square_and_double_residue (next := 23998) h11 (by decide))
  have h13 : 2^8014 ≡ 32056 [MOD 32057] := by
    simpa only [show 4007+4007 = 8014 by decide] using
      (square_residue (next := 32056) h12 (by decide))
  have h : 1+2^8014 ≡ 1+32056 [MOD 32057] := (Nat.ModEq.refl 1).add h13
  unfold seedBlock
  rw [show 2*4007 = 8014 by decide]
  exact (h.dvd_iff (dvd_refl 32057)).mpr (by norm_num)

theorem four_thousand_seven_excluded {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hCore : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (hMod : padicValNat 2 n % 4 = 2) (hFive : ¬ 5 ∣ padicValNat 2 n) :
    ¬ 4007 ∣ padicValNat 2 n := by
  intro hDiv
  have hEq : padicValNat 2 n = 2*(padicValNat 2 n / 2) := by omega
  rw [hEq] at hDiv
  have hPrime : Nat.Prime 4007 := by norm_num
  rcases hPrime.dvd_mul.mp hDiv with hEven | hHalf
  · exact (by decide : ¬ 4007 ∣ 2) hEven
  · exact forbidden_half_exponent_divisor hn hCore hMod hFive
      (by norm_num : Nat.Prime 32057) (by decide) (by decide) seed_divisor_for_4007 hHalf

#print axioms seed_divisor_for_4007
#print axioms four_thousand_seven_excluded

end Erdos1052CoreFiveResidues
