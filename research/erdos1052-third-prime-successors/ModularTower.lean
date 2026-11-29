import FormalConjectures.ErdosProblems.«1052»
import Mathlib.FieldTheory.Finite.Basic

/-! Modular criteria for excluding the 17-adic tower and lifting supply. -/

namespace Erdos1052ThirdPrimeSuccessors

open Finset

private theorem binaryPow {p : ℕ} (a : ZMod p) (e : ℕ) : a^e = npowBinRec e a := by
  induction e with
  | zero => simp [npowBinRec_zero]
  | succ e ih => rw [pow_succ, npowBinRec_succ, ih]

def avoidsTower (p : ℕ) : Prop :=
  ¬17^2 ∣ p-1 ∧
    (npowBinRec 136 (2 : ZMod p) ≠ 1 ∨
      (npowBinRec 4 (2 : ZMod p) ≠ -1 ∧ npowBinRec 68 (2 : ZMod p) = 1))

theorem no_tower_member {p j : ℕ} (prime : p.Prime) (odd : p ≠ 2)
    (cert : avoidsTower p) : ¬ p ∣ (16:ℕ)^(17^j)+1 := by
  intro divides
  let : Fact p.Prime := ⟨prime⟩
  let : Fact (2 < p) := ⟨by have := prime.two_le; omega⟩
  let a : ZMod p := 2
  have root : a^(4*17^j) = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr divides
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at hz
    rw [pow_mul, show a^4 = 16 by norm_num [a]]
    exact eq_neg_of_add_eq_zero_left hz
  have twice : a^(8*17^j) = 1 := by
    rw [show 8*17^j = (4*17^j)*2 by ring, pow_mul, root]
    norm_num
  rcases cert.2 with excludes | finishes
  · have nz : a ≠ 0 := by
      intro z
      have e : 8*17^j ≠ 0 := by positivity
      simp [z,e] at twice
    have period := orderOf_dvd_iff_pow_eq_one.mpr twice
    have period_p := ZMod.orderOf_dvd_card_sub_one nz
    obtain ⟨x,y,hx,hy,split⟩ := exists_dvd_and_dvd_of_dvd_mul period
    obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 17)).mp hy
    have y_p : 17^k ∣ p-1 := (dvd_mul_left _ _).trans (split ▸ period_p)
    have hk : k ≤ 1 := by
      by_contra! h
      exact cert.1 ((pow_dvd_pow 17 h).trans y_p)
    have short : orderOf a ∣ 136 := by
      rw [split, show 136=8*17^1 by decide]
      exact Nat.mul_dvd_mul hx (pow_dvd_pow 17 hk)
    exact excludes (by rw [← binaryPow]; exact orderOf_dvd_iff_pow_eq_one.mp short)
  · by_cases zero : j = 0
    · exact finishes.1 (by rw [← binaryPow]; simpa [a,zero] using root)
    · have period68 : orderOf a ∣ 68 :=
        orderOf_dvd_iff_pow_eq_one.mpr (by rw [binaryPow]; exact finishes.2)
      have d : 68 ∣ 4*17^j :=
        Nat.mul_dvd_mul_left 4 (pow_dvd_pow 17 (Nat.pos_of_ne_zero zero))
      exact ZMod.neg_one_ne_one (root.symm.trans (orderOf_dvd_iff_pow_eq_one.mp (period68.trans d)))

theorem successor_dvd_of_residue {p q d e : ℕ}
    (seed : npowBinRec d (q : ZMod p) = -1) (residue : e % (2*d) = d) :
    p ∣ 1+q^e := by
  have base : p ∣ 1+q^d := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, binaryPow, seed, add_neg_cancel]
  let m := e / (2*d)
  have h : d+(2*d)*m = e := by
    have add_div := Nat.mod_add_div e (2*d)
    rwa [residue] at add_div
  have exponent : e = d*(2*m+1) := by rw [← h]; ring
  have odd : Odd (2*m+1) := ⟨m,rfl⟩
  have divisibility := odd.nat_add_dvd_pow_add_pow 1 (q^d)
  rw [one_pow,← pow_mul,← exponent] at divisibility
  exact base.trans divisibility

end Erdos1052ThirdPrimeSuccessors

#print axioms Erdos1052ThirdPrimeSuccessors.no_tower_member
#print axioms Erdos1052ThirdPrimeSuccessors.successor_dvd_of_residue
