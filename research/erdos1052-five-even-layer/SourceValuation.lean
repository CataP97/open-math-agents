import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.Ring

/-! Exact valuations in the factors supplying a prime to a unitary perfect number. -/

namespace Erdos1052EvenLayer

theorem dvd_pow_add_one_iff {p q e : ℕ} :
    p ∣ q^e + 1 ↔ (q : ZMod p)^e = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, add_eq_zero_iff_eq_neg]

private theorem subtraction_lift {p x k : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hx : 1 < x) (hd : p ∣ x-1) (hNo : ¬ p ∣ x) (hk : k ≠ 0) :
    (x^k-1).factorization p = (x-1).factorization p + k.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  simpa only [one_pow, Nat.factorization_def _ hp] using
    padicValNat.pow_sub_pow (hp.odd_of_ne_two (by omega)) hx hd hNo hk

/-- The contribution of a source (q^e+1) is its Fermat valuation
modulo powers of (p), plus the valuation of the exponent. -/
theorem source_valuation {p q e : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hq : 1 < q) (he : e ≠ 0) (hSource : p ∣ q^e+1) :
    (q^e+1).factorization p = (q^(p-1)-1).factorization p + e.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨hp2⟩
  have hpNoTwo : ¬ p ∣ 2 := fun h => (Nat.not_le_of_gt hp2) (Nat.le_of_dvd (by decide) h)
  have hpNoSub : ¬ p ∣ p-1 := fun h =>
    (Nat.not_le_of_gt (by omega : p-1 < p)) (Nat.le_of_dvd (by omega) h)
  have hNoPow : ¬ p ∣ q^e := fun h =>
    hp.not_dvd_one ((Nat.dvd_add_right h).mp hSource)
  have hNoQ : ¬ p ∣ q := fun h => hNoPow (dvd_pow h he)
  have hqCast : (q : ZMod p) ≠ 0 := fun h =>
    hNoQ ((ZMod.natCast_eq_zero_iff q p).mp h)
  have hSign := dvd_pow_add_one_iff.mp hSource
  have hSmall : ¬ p ∣ q^e-1 := by
    intro h
    have hZero := (ZMod.natCast_eq_zero_iff (q^e-1) p).mpr h
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_one, hSign] at hZero
    exact ZMod.neg_one_ne_one (sub_eq_zero.mp hZero)
  have hTwoFactor : (2*e).factorization p = e.factorization p := by
    rw [Nat.factorization_mul (by decide) he, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpNoTwo, zero_add]
  have hSquared : (q^(2*e)-1).factorization p = (q^e+1).factorization p := by
    rw [Nat.mul_comm 2 e, pow_mul, ← one_pow 2, Nat.pow_two_sub_pow_two,
      Nat.factorization_mul (by omega)
        (Nat.sub_ne_zero_of_lt (one_lt_pow' hq he)),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hSmall, add_zero, one_pow]
  have hDoubled : p ∣ q^(2*e)-1 := by
    rw [Nat.mul_comm 2 e, pow_mul, ← one_pow 2, Nat.pow_two_sub_pow_two]
    exact hSource.mul_right _
  have hSubDvd : p ∣ q^(p-1)-1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_one,
      ZMod.pow_card_sub_one_eq_one hqCast, sub_self]
  have hLeft := subtraction_lift hp hp2 (one_lt_pow' hq (by omega : 2*e ≠ 0))
    hDoubled (fun h => hNoQ (hp.dvd_of_dvd_pow h)) (by omega : p-1 ≠ 0)
  have hRight := subtraction_lift hp hp2 (one_lt_pow' hq (by omega : p-1 ≠ 0))
    hSubDvd (fun h => hNoQ (hp.dvd_of_dvd_pow h)) (by omega : 2*e ≠ 0)
  rw [← pow_mul, hSquared, Nat.factorization_eq_zero_of_not_dvd hpNoSub, add_zero] at hLeft
  rw [← pow_mul, hTwoFactor] at hRight
  rw [Nat.mul_comm (p-1) (2*e)] at hRight
  exact hLeft.symm.trans hRight

theorem source_single_iff {p q e : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hq : 1 < q) (he : e ≠ 0) (hSource : p ∣ q^e+1) :
    (q^e+1).factorization p = 1 ↔
      ¬ p^2 ∣ q^(p-1)-1 ∧ ¬ p ∣ e := by
  have hVal := source_valuation hp hp2 hq he hSource
  have hFermatPos : q^(p-1)-1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (one_lt_pow' hq (by omega))
  have : Fact p.Prime := ⟨hp⟩
  have hFermat : p ∣ q^(p-1)-1 := by
    have hqCast : (q : ZMod p) ≠ 0 := by
      intro h
      have hd := dvd_pow ((ZMod.natCast_eq_zero_iff q p).mp h) he
      exact hp.not_dvd_one ((Nat.dvd_add_right hd).mp hSource)
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_one,
      ZMod.pow_card_sub_one_eq_one hqCast, sub_self]
  have hPos := hp.factorization_pos_of_dvd hFermatPos hFermat
  rw [hp.pow_dvd_iff_le_factorization hFermatPos, hp.dvd_iff_one_le_factorization he, hVal]
  omega

theorem binary_source_single_iff {p a : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (ha : a ≠ 0) (hSource : p ∣ 2^a+1) :
    (2^a+1).factorization p = 1 ↔
      ¬ p^2 ∣ 2^(p-1)-1 ∧ ¬ p ∣ a :=
  source_single_iff hp hp2 (by decide) ha hSource

#print axioms Erdos1052EvenLayer.source_valuation
#print axioms Erdos1052EvenLayer.source_single_iff
#print axioms Erdos1052EvenLayer.binary_source_single_iff

end Erdos1052EvenLayer
