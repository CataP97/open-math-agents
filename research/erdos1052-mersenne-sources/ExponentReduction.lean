import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.Ring

/-! Reducing a source exponent at a Mersenne prime to its relevant gcd. -/

namespace Erdos1052MersenneSources

theorem dvd_pow_add_one_iff {p q e : ℕ} :
    p ∣ q^e+1 ↔ (q : ZMod p)^e = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, add_eq_zero_iff_eq_neg]

private theorem neg_one_ne_one {p : ℕ} (hp : 2 < p) : (-1 : ZMod p) ≠ 1 := by
  intro h
  have hTwo : (2 : ZMod p) = 0 := by
    have hAdd := congrArg (fun x : ZMod p => x + (1 : ZMod p)) h
    change -(1 : ZMod p)+1=1+1 at hAdd
    rw [neg_add_cancel, one_add_one_eq_two] at hAdd
    exact hAdd.symm
  have hDvd := (ZMod.natCast_eq_zero_iff 2 p).mp hTwo
  exact (Nat.not_le_of_gt hp) (Nat.le_of_dvd (by decide : 0 < (2:ℕ)) hDvd)

theorem gcd_exponent_iff {p q e m : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hSize : p-1 = 2*m) (hOddM : Odd m) (he : 0 < e) :
    p ∣ q^e+1 ↔ Odd e ∧ p ∣ q^(e.gcd m)+1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [dvd_pow_add_one_iff, dvd_pow_add_one_iff]
  have hNeg := neg_one_ne_one hp2
  constructor
  · intro hPow
    have hNonzero : (q : ZMod p) ≠ 0 := by
      intro hq
      rw [hq, zero_pow he.ne'] at hPow
      exact neg_ne_zero.mpr one_ne_zero hPow.symm
    have hPeriod := ZMod.pow_card_sub_one_eq_one hNonzero
    have hOdd : Odd e := by
      by_contra hNot
      obtain ⟨t, ht⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hNot)
      have hCompare := congrArg (fun z : ZMod p => z^m) hPow
      change ((q : ZMod p)^e)^m = (-1 : ZMod p)^m at hCompare
      rw [hOddM.neg_one_pow, ← pow_mul, ht,
        show 2*t*m=(p-1)*t by rw [hSize]; ring, pow_mul, hPeriod, one_pow] at hCompare
      exact hNeg hCompare.symm
    have hTwice : (q : ZMod p)^(2*e) = 1 := by
      rw [Nat.mul_comm 2 e, pow_mul, hPow]
      norm_num
    have hOrder := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hTwice)
      (orderOf_dvd_of_pow_eq_one hPeriod)
    rw [hSize, Nat.gcd_mul_left] at hOrder
    have hSquare : ((q : ZMod p)^(e.gcd m))^2 = (1 : ZMod p)^2 := by
      rw [one_pow, ← pow_mul, Nat.mul_comm]
      exact orderOf_dvd_iff_pow_eq_one.mp hOrder
    have hIsNotOne : (q : ZMod p)^(e.gcd m) ≠ 1 := by
      intro hUnit
      obtain ⟨t, ht⟩ := Nat.gcd_dvd_left e m
      have hE : (q : ZMod p)^e = 1 := by
        rw [ht, pow_mul, hUnit, one_pow]
      exact hNeg (hPow.symm.trans hE)
    exact ⟨hOdd, (eq_or_eq_neg_of_sq_eq_sq _ _ hSquare).resolve_left hIsNotOne⟩
  · rintro ⟨hOdd, hG⟩
    obtain ⟨t, ht⟩ := Nat.gcd_dvd_left e m
    have hOddT : Odd t := Nat.Odd.of_mul_right (ht ▸ hOdd)
    rw [ht, pow_mul, hG, hOddT.neg_one_pow]

theorem mersenne_parameters {p k : ℕ} (hp : p.Prime) (hk : p+1 = 2^k) :
    k.Prime ∧ 2 < p ∧ p-1 = 2*(2^(k-1)-1) ∧ Odd (2^(k-1)-1) := by
  have hpM : p = mersenne k := by unfold mersenne; omega
  have hkPrime := Nat.Prime.of_mersenne (hpM ▸ hp)
  have hkMin := hkPrime.two_le
  have hPow : 2^k = 2*2^(k-1) := by
    conv_lhs => rw [show k = k-1+1 by omega, pow_succ']
  have hLarge : 4 ≤ 2^k := by
    simpa using Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) hkMin
  exact ⟨hkPrime, by omega, by omega, mersenne_odd.mpr (by omega)⟩

/-- The pure binary factor cannot supply a Mersenne prime when the binary
exponent is a multiple of four, including the prime 3. -/
theorem mersenne_not_binary_source {p k a : ℕ} (hp : p.Prime) (hk : p+1=2^k)
    (ha : 4 ∣ a) : ¬p ∣ 2^a+1 := by
  obtain ⟨hkPrime, hp2, _, _⟩ := mersenne_parameters hp hk
  have hNeg := neg_one_ne_one hp2
  have hPower : (2 : ZMod p)^k = 1 := by
    have h := congrArg (fun j : ℕ => (j : ZMod p)) hk
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat,
      ZMod.natCast_self, zero_add] using h.symm
  intro h
  have hBad : (2 : ZMod p)^a = -1 := dvd_pow_add_one_iff.mp h
  by_cases hTwo : k = 2
  · obtain ⟨j, hj⟩ := ha
    have hA : a = k*(2*j) := by rw [hTwo, hj]; ring
    have hGood : (2 : ZMod p)^a = 1 := by rw [hA, pow_mul, hPower, one_pow]
    exact hNeg (hBad.symm.trans hGood)
  · have hOdd := hkPrime.odd_of_ne_two hTwo
    have h := congrArg (fun z : ZMod p => z^k) hBad
    change ((2 : ZMod p)^a)^k = (-1 : ZMod p)^k at h
    rw [hOdd.neg_one_pow, pow_right_comm, hPower, one_pow] at h
    exact hNeg h.symm

theorem mersenne_source_iff {p k q e : ℕ} (hp : p.Prime) (hk : p+1=2^k) (he : 0 < e) :
    p ∣ q^e+1 ↔ Odd e ∧ p ∣ q^(e.gcd (2^(k-1)-1))+1 := by
  obtain ⟨_, hp2, hSize, hOdd⟩ := mersenne_parameters hp hk
  exact gcd_exponent_iff hp hp2 hSize hOdd he

/-- A nonlinear source exponent has a prime factor whose order of 2 divides k-1. -/
theorem nonlinear_source_order {p k q e : ℕ} (hp : p.Prime) (hk : p+1=2^k)
    (he : 0 < e) (hSource : p ∣ q^e+1) (hNonlinear : ¬p ∣ q+1) :
    ∃ l : ℕ, l.Prime ∧ l ∣ e ∧ orderOf (2 : ZMod l) ∣ k-1 := by
  let m := 2^(k-1)-1
  have hReduced := ((mersenne_source_iff hp hk he).mp hSource).2
  have hGcd : e.gcd m ≠ 1 := by
    intro hg
    apply hNonlinear
    simpa only [show e.gcd (2^(k-1)-1) = 1 from hg, pow_one] using hReduced
  obtain ⟨l, hl, hLG⟩ := Nat.exists_prime_and_dvd hGcd
  have hLm := hLG.trans (Nat.gcd_dvd_right e m)
  have hMod : ((2 : ZMod l)^(k-1)-1) = 0 := by
    have h := (ZMod.natCast_eq_zero_iff m l).mpr hLm
    have hPos : 1 ≤ (2:ℕ)^(k-1) := Nat.one_le_pow _ _ (by decide)
    simpa only [m, Nat.cast_sub hPos, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using h
  exact ⟨l, hl, hLG.trans (Nat.gcd_dvd_left e m),
    orderOf_dvd_of_pow_eq_one (sub_eq_zero.mp hMod)⟩

/-- On a source of a simple prime, the reduced exponent supplies the very
same single copy and the full source exponent is coprime to the target. -/
theorem single_copy_reduced_source {p k q e : ℕ} (hp : p.Prime) (hk : p+1=2^k)
    (he : 0 < e) (hSource : p ∣ q^e+1)
    (hSingle : (q^e+1).factorization p = 1) :
    (q^(e.gcd (2^(k-1)-1))+1).factorization p = 1 ∧ ¬ p ∣ e := by
  let g := e.gcd (2^(k-1)-1)
  obtain ⟨hOdd, hDiv⟩ := (mersenne_source_iff hp hk he).mp hSource
  obtain ⟨t, ht⟩ := Nat.gcd_dvd_left e (2^(k-1)-1)
  have hE : e = g*t := ht
  have hOddT : Odd t := Nat.Odd.of_mul_right (hE ▸ hOdd)
  have hSmall : ¬p ∣ q^g := by
    intro hBad
    have hOne : p ∣ 1 := (Nat.dvd_add_right hBad).mp hDiv
    exact hp.not_dvd_one hOne
  have hpOdd : Odd p := hp.odd_of_ne_two (by
    have h := (mersenne_parameters hp hk).2.1
    omega)
  have : Fact p.Prime := ⟨hp⟩
  have hLTE : (q^e+1).factorization p = (q^g+1).factorization p + t.factorization p := by
    simp only [Nat.factorization_def _ hp]
    have h := padicValNat.pow_add_pow (p := p) (x := q^g) (y := 1) hpOdd hDiv hSmall hOddT
    rwa [one_pow, ← pow_mul, ← hE] at h
  rw [hSingle] at hLTE
  have hPos : 0 < (q^g+1).factorization p :=
    hp.factorization_pos_of_dvd (show q^g+1 ≠ 0 by omega) hDiv
  have htNo : ¬p ∣ t := by
    intro htD
    have hVal : 0 < t.factorization p := hp.factorization_pos_of_dvd hOddT.pos.ne' htD
    omega
  have hgNo : ¬p ∣ g := by
    intro hgD
    have hpg : p ∣ 2^(k-1)-1 := hgD.trans (Nat.gcd_dvd_right _ _)
    have hSize := (mersenne_parameters hp hk).2.2.1
    have hpSub : p ∣ p-1 := by rw [hSize]; exact hpg.mul_left _
    have hp1 := hp.one_lt
    have := Nat.le_of_dvd (show 0 < p-1 by omega) hpSub
    omega
  change (q^g+1).factorization p = 1 ∧ ¬p∣e
  exact ⟨by omega, fun heD => by
    rw [hE] at heD
    exact (hp.dvd_mul.mp heD).elim hgNo htNo⟩

#print axioms gcd_exponent_iff
#print axioms mersenne_not_binary_source
#print axioms nonlinear_source_order
#print axioms single_copy_reduced_source

end Erdos1052MersenneSources
