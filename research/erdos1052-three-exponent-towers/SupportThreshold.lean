import TowerCounting

/-! All odd source primes other than five exceed the exact small-prime threshold. -/

namespace Erdos1052ThreeExponentTowers

open Erdos1052MersenneSources (dvd_pow_add_one_iff)

theorem source_order_decomposition {p u : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hp5 : p≠5)
    (hu : Odd u) (hTop : p ∣ 9^u+1) :
    ∃ d : ℕ, 1 < d ∧ d ∣ u ∧ orderOf (3 : ZMod p) = 4*d ∧ 4*d ∣ p-1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨hp2⟩
  let a : ZMod p := 3
  have hNine : (9 : ZMod p) = a^2 := by norm_num [a]
  have hTopA : a^(2*u) = -1 := by
    simpa only [Nat.cast_ofNat, hNine, ←pow_mul] using dvd_pow_add_one_iff.mp hTop
  have hNonzero : a ≠ 0 := by
    intro h
    have hExponent : 2*u ≠ 0 := Nat.mul_ne_zero (by decide) hu.pos.ne'
    rw [h, zero_pow hExponent] at hTopA
    exact (neg_ne_zero.mpr one_ne_zero) hTopA.symm
  have hYPow : (a^4)^u = 1 := by
    rw [←pow_mul, show 4*u=(2*u)*2 by ring, pow_mul, hTopA]
    norm_num
  let d := orderOf (a^4)
  have hd : d ∣ u := orderOf_dvd_of_pow_eq_one hYPow
  have hdOdd : Odd d := by
    obtain ⟨r, hr⟩ := hd
    exact Nat.Odd.of_mul_left (hr ▸ hu)
  have hDNontrivial : 1 < d := by
    by_contra! h
    have hEq : d=1 := by have := hdOdd.pos; omega
    have hOrder := pow_orderOf_eq_one (a^4)
    change (a^4)^d = 1 at hOrder
    rw [hEq, pow_one] at hOrder
    have hs : (a^2)^2=(1:ZMod p)^2 := by
      rw [←pow_mul,show (2:ℕ)*2=4 by decide,one_pow,hOrder]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hs with hOne | hNeg
    · rw [pow_mul,hOne,one_pow] at hTopA
      exact ZMod.neg_one_ne_one hTopA.symm
    · have hTen : p∣(3:ℕ)^2+1 := dvd_pow_add_one_iff.mpr (by simpa only [a, Nat.cast_ofNat] using hNeg)
      have hDvd : p∣2*5 := by simpa only [show (3:ℕ)^2+1=2*5 by decide] using hTen
      rcases hp.dvd_mul.mp hDvd with hTwo | hFive
      · exact (Nat.not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hTwo)
      · exact hp5 (((Nat.dvd_prime Nat.prime_five).mp hFive).resolve_left hp.ne_one)
  have hFour : 4 ∣ orderOf a := by
    have hSq : (a^u)^2=-1 := by rw [←pow_mul,Nat.mul_comm]; exact hTopA
    have h := orderOf_pow_dvd (x := a) u
    rwa [order_four_of_sq hSq] at h
  have hD : d ∣ orderOf a := orderOf_pow_dvd (x := a) 4
  have hCoprime : Nat.Coprime 4 d := by
    have hTwo : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr fun hdvd =>
      (Nat.not_even_iff_odd.mpr hdOdd) (even_iff_two_dvd.mpr hdvd)
    simpa using hTwo.pow_left 2
  have hUpper : orderOf a ∣ 4*d := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul]
    exact pow_orderOf_eq_one (a^4)
  have hExact : orderOf a = 4*d := Nat.dvd_antisymm hUpper
    (hCoprime.mul_dvd_of_dvd_of_dvd hFour hD)
  have hDiv := ZMod.orderOf_dvd_card_sub_one hNonzero
  rw [hExact] at hDiv
  exact ⟨d, hDNontrivial, hd, hExact, hDiv⟩

theorem least_other_odd_prime {p u : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hp5 : p≠5)
    (hu : Odd u) (hAvoid : ∀ q ∈ smallExcluded, ¬q ∣ u)
    (hTop : p ∣ 9^u+1) : 149 ≤ p := by
  by_contra! hp149
  obtain ⟨d, hd, hdu, _, hdp⟩ := source_order_decomposition hp hp2 hp5 hu hTop
  obtain ⟨l, hl, hld⟩ := Nat.exists_prime_and_dvd hd.ne'
  have hlLarge := large_prime_of_restriction hu hAvoid hl (hld.trans hdu)
  have hDiv : 4*l ∣ p-1 := (mul_dvd_mul_left 4 hld).trans hdp
  obtain ⟨t, ht⟩ := hDiv
  have hNotZero : t ≠ 0 := by
    intro h
    simp [h] at ht
    omega
  have htOne : t=1 := by
    by_contra h
    have htTwo : 2 ≤ t := by omega
    have hBelow : (4*23)*2 ≤ (4*l)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hlLarge) htTwo
    omega
  rw [htOne, mul_one] at ht
  have hlUpper : l < 37 := by omega
  have hTable : ∀ i : Fin 37, 23 ≤ i.val → i.val.Prime →
      i.val=23 ∨ i.val=29 ∨ i.val=31 := by decide
  rcases hTable ⟨l,hlUpper⟩ hlLarge hl with h | h | h
  · change l=23 at h
    have hEq : p=93 := by omega
    exact (by decide : ¬Nat.Prime 93) (hEq ▸ hp)
  · change l=29 at h
    have hEq : p=117 := by omega
    exact (by decide : ¬Nat.Prime 117) (hEq ▸ hp)
  · change l=31 at h
    have hEq : p=125 := by omega
    exact (by decide : ¬Nat.Prime 125) (hEq ▸ hp)

/-- The source at 3 contributes precisely one copy of the already
repeated prime 5 in the restricted branch. -/
theorem five_single_copy {u : ℕ} (hu : Odd u) (hAvoid : ¬5∣u) :
    (9^u+1).factorization 5=1 := by
  have hp := Nat.prime_five
  have : Fact (Nat.Prime 5) := ⟨hp⟩
  have hLTE : (9^u+1).factorization 5 = (10:ℕ).factorization 5+u.factorization 5 := by
    simpa only [one_pow, Nat.factorization_def _ hp] using
      padicValNat.pow_add_pow (p := 5) (x := 9) (y := 1)
        (by decide) (by decide) (by decide) hu
  rw [Nat.factorization_eq_zero_of_not_dvd hAvoid, add_zero] at hLTE
  have hPos : 1 ≤ (10:ℕ).factorization 5 :=
    (hp.dvd_iff_one_le_factorization (by decide)).mp (by decide)
  have hNo : ¬2 ≤ (10:ℕ).factorization 5 := fun h =>
    (by decide : ¬(5:ℕ)^2∣10) ((hp.pow_dvd_iff_le_factorization (by decide)).mpr h)
  omega

theorem binary_five_source_iff (a : ℕ) :
    5 ∣ 2^a+1 ↔ a%4=2 := by
  have hSq : (2 : ZMod 5)^2 = -1 := by decide
  have hTable : ∀ i : Fin 4, (2 : ZMod 5)^i.val = -1 ↔ i.val=2 := by decide
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Fact (2 < (5:ℕ)) := ⟨by decide⟩
  have hOrder : orderOf (2 : ZMod 5) = 4 := order_four_of_sq hSq
  have hReduce := pow_mod_orderOf (x := (2 : ZMod 5)) a
  rw [hOrder] at hReduce
  rw [dvd_pow_add_one_iff, Nat.cast_ofNat, ← hReduce]
  exact hTable ⟨a%4, Nat.mod_lt _ (by decide)⟩

theorem threshold_149_example : Nat.Prime 149 ∧ 149 ∣ 9^37+1 := by decide

#print axioms source_order_decomposition
#print axioms least_other_odd_prime
#print axioms five_single_copy
#print axioms binary_five_source_iff
#print axioms threshold_149_example

end Erdos1052ThreeExponentTowers
