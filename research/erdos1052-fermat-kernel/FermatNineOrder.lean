import FermatNine

/-! Powers equal to minus one between distinct factors of F₉. -/

namespace Erdos1052FermatNine

open Finset Erdos1052Pocklington

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem two_power_divides_of_common_minus_one {K : Type*} [Ring K] {x : K}
    (hOne : (-1 : K) ≠ 1) {k d e : ℕ} (hd : 2^k ∣ d)
    (hx : x^d = -1) (hy : x^e = -1) : 2^k ∣ e := by
  by_contra hNo
  have he : e ≠ 0 := fun h => hNo (h ▸ dvd_zero _)
  obtain ⟨j,m,hm,hE⟩ := Nat.exists_eq_two_pow_mul_odd he
  have hJ : j < k := by
    by_contra! h
    apply hNo
    rw [hE]
    exact (Nat.pow_dvd_pow 2 h).trans (dvd_mul_right _ _)
  obtain ⟨t,hD⟩ := (Nat.pow_dvd_pow 2 (by omega : j+1 ≤ k)).trans hd
  have hEq : d*m = e*(2*t) := by rw [hD,hE,pow_succ]; ring
  have hSame : (x^d)^m = (x^e)^(2*t) := by rw [← pow_mul,← pow_mul,hEq]
  have ht : Even (2*t) := ⟨t,by omega⟩
  rw [hx,hy,hm.neg_one_pow,ht.neg_one_pow] at hSame
  exact hOne hSame

private theorem natCast_predecessor {p : ℕ} (hp : 0 < p) :
    ((p-1 : ℕ) : ZMod p) = -1 := by
  rw [Nat.cast_sub (Nat.succ_le_of_lt hp),ZMod.natCast_self,Nat.cast_one,zero_sub]

private theorem power_minus_one_0_1 :
    ((7455602825647884208337395736200454918783366342657 : ℕ) : ZMod 2424833)^1212416 = -1 := by
  rw [pow_eq_of_modularPow (n := 2424833) (a := 7455602825647884208337395736200454918783366342657)
    (exponent := 1212416) (bits := 21) (residue := 2424832)
    (by decide +kernel) (by decide +kernel)]
  exact natCast_predecessor (p := 2424833) (by decide +kernel)

private theorem power_minus_one_0_2 :
    ((741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 : ℕ) : ZMod 2424833)^1212416 = -1 := by
  rw [pow_eq_of_modularPow (n := 2424833) (a := 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737)
    (exponent := 1212416) (bits := 21) (residue := 2424832)
    (by decide +kernel) (by decide +kernel)]
  exact natCast_predecessor (p := 2424833) (by decide +kernel)

private theorem power_minus_one_1_0 :
    ((2424833 : ℕ) : ZMod 7455602825647884208337395736200454918783366342657)^3727801412823942104168697868100227459391683171328 = -1 := by
  rw [pow_eq_of_modularPow (n := 7455602825647884208337395736200454918783366342657) (a := 2424833)
    (exponent := 3727801412823942104168697868100227459391683171328) (bits := 162) (residue := 7455602825647884208337395736200454918783366342656)
    (by decide +kernel) (by decide +kernel)]
  exact natCast_predecessor (p := 7455602825647884208337395736200454918783366342657) (by decide +kernel)

private theorem power_minus_one_1_2 :
    ((741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 : ℕ) : ZMod 7455602825647884208337395736200454918783366342657)^1863900706411971052084348934050113729695841585664 = -1 := by
  rw [pow_eq_of_modularPow (n := 7455602825647884208337395736200454918783366342657) (a := 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737)
    (exponent := 1863900706411971052084348934050113729695841585664) (bits := 161) (residue := 7455602825647884208337395736200454918783366342656)
    (by decide +kernel) (by decide +kernel)]
  exact natCast_predecessor (p := 7455602825647884208337395736200454918783366342657) (by decide +kernel)

private theorem power_minus_one_2_0 :
    ((2424833 : ℕ) : ZMod 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737)^370820031313765400762393570950968737029970390548759511952910658072207879752352504046409355846970368 = -1 := by
  rw [pow_eq_of_modularPow (n := 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737) (a := 2424833)
    (exponent := 370820031313765400762393570950968737029970390548759511952910658072207879752352504046409355846970368) (bits := 328) (residue := 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940736)
    (by decide +kernel) (by decide +kernel)]
  exact natCast_predecessor (p := 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737) (by decide +kernel)

private theorem power_minus_one_2_1 :
    ((7455602825647884208337395736200454918783366342657 : ℕ) : ZMod 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737)^185410015656882700381196785475484368514985195274379755976455329036103939876176252023204677923485184 = -1 := by
  rw [pow_eq_of_modularPow (n := 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737) (a := 7455602825647884208337395736200454918783366342657)
    (exponent := 185410015656882700381196785475484368514985195274379755976455329036103939876176252023204677923485184) (bits := 327) (residue := 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940736)
    (by decide +kernel) (by decide +kernel)]
  exact natCast_predecessor (p := 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737) (by decide +kernel)

private theorem exists_cross_minus_one_exponent {p q : ℕ}
    (hp : p ∈ primes) (hq : q ∈ primes) (hne : q ≠ p) :
    ∃ d : ℕ, 512 ∣ d ∧ (q : ZMod p)^d = -1 := by
  simp only [primes,mem_insert,mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact (hne rfl).elim
  · exact ⟨1212416,by decide +kernel,power_minus_one_0_1⟩
  · exact ⟨1212416,by decide +kernel,power_minus_one_0_2⟩
  · exact ⟨3727801412823942104168697868100227459391683171328,by decide +kernel,power_minus_one_1_0⟩
  · exact (hne rfl).elim
  · exact ⟨1863900706411971052084348934050113729695841585664,by decide +kernel,power_minus_one_1_2⟩
  · exact ⟨370820031313765400762393570950968737029970390548759511952910658072207879752352504046409355846970368,by decide +kernel,power_minus_one_2_0⟩
  · exact ⟨185410015656882700381196785475484368514985195274379755976455329036103939876176252023204677923485184,by decide +kernel,power_minus_one_2_1⟩
  · exact (hne rfl).elim

/-- A checked negative-one power forces every contributing exponent to
contain its stated power of two. -/
theorem cross_supply_requires_two_power {p q e d k : ℕ} (hp : 2 < p)
    (hD : 2^k ∣ d) (hQ : (q : ZMod p)^d = -1) (hd : p ∣ q^e+1) : 2^k ∣ e := by
  have hZ := (ZMod.natCast_eq_zero_iff (q^e+1) p).mpr hd
  push_cast at hZ
  have hE : (q : ZMod p)^e = -1 := eq_neg_of_add_eq_zero_left hZ
  have hOne : (-1 : ZMod p) ≠ 1 := by
    intro he
    have hTwo : (2 : ZMod p) = 0 := by linear_combination -he
    have hDiv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using hTwo)
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide : 0 < 2) hDiv)
  exact two_power_divides_of_common_minus_one hOne hD hQ hE

/-- Internal odd supply between distinct F₉ factors requires an
exponent divisible by 512. -/
theorem cross_supply_requires_512 {p q e : ℕ}
    (hp : p ∈ primes) (hq : q ∈ primes) (hne : q ≠ p)
    (hd : p ∣ q^e+1) : 512 ∣ e := by
  have hp4 := (info hp).2.1
  obtain ⟨d,hd512,hQ⟩ := exists_cross_minus_one_exponent hp hq hne
  exact cross_supply_requires_two_power (k := 9) (by omega) hd512 hQ hd

#print axioms cross_supply_requires_512

end Erdos1052FermatNine
