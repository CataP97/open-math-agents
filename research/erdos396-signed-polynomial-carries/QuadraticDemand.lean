import QuadraticBlock
import WindowDemand
import Mathlib.Data.Nat.Prime.Factorial

/-! The exact comparison of the signed quadratic supply and window demand. -/

namespace Erdos396SignedCarry

theorem quadratic_anchor {p n i s d : ℕ} {c : ℤ} (pr : p.Prime) (spos : 0 < s)
    (ipos : i < n) (small : 2*(i+c.natAbs+d) < p)
    (repr : (n:ℤ)=i+c*(p:ℤ)^s+d*(p:ℤ)^(2*s)) :
    p^s ∣ n-i ∧ (n-i).factorization p=if c=0 then 2*s else s := by
  have shape : ((n-i:ℕ):ℤ)=(p:ℤ)^s*(c+d*(p:ℤ)^s) := by
    rw [Nat.cast_sub ipos.le,repr,two_mul,pow_add]
    ring
  have anchor : p^s ∣ n-i := by
    apply Int.natCast_dvd_natCast.mp
    exact ⟨c+d*(p:ℤ)^s,by rw [Nat.cast_pow]; exact shape⟩
  refine ⟨anchor,?_⟩
  by_cases cz : c=0
  · have alive : d ≠ 0 := by
      intro dz
      simp [cz,dz] at repr
      omega
    have raw : n-i=p^(2*s)*d := by
      have lifted : ((n-i:ℕ):ℤ)=(p:ℤ)^(2*s)*(d:ℤ) := by
        rw [Nat.cast_sub ipos.le,repr,cz,zero_mul,add_zero]
        ring
      exact_mod_cast lifted
    have none : ¬p ∣ d := fun hd => by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero alive) hd
      omega
    rw [if_pos cz,raw,Nat.factorization_mul (pow_ne_zero _ pr.ne_zero) alive,
      Finsupp.add_apply,Nat.factorization_pow_self pr,Nat.factorization_eq_zero_of_not_dvd none,add_zero]
  · let y : ℤ := c+(d:ℤ)*(p:ℤ)^s
    have tp : 0 < (p:ℤ)^s := by
      have ppos : (0:ℤ) < p := by exact_mod_cast pr.pos
      positivity
    have yp : 0 < y := by
      have h : (0:ℤ) < ((n-i:ℕ):ℤ) := by exact_mod_cast (show 0 < n-i by omega)
      change ((n-i:ℕ):ℤ)=(p:ℤ)^s*y at shape
      by_contra! notPos
      have := mul_nonpos_of_nonneg_of_nonpos tp.le notPos
      rw [shape] at h
      omega
    let z := y.toNat
    have castZ : (z:ℤ)=y := Int.toNat_of_nonneg yp.le
    have z0 : z ≠ 0 := by
      intro eq
      rw [eq,Nat.cast_zero] at castZ
      omega
    have raw : n-i=p^s*z := by
      have lifted : ((n-i:ℕ):ℤ)=(p:ℤ)^s*(z:ℤ) := by
        rw [castZ]
        exact shape
      exact_mod_cast lifted
    have none : ¬p ∣ z := by
      intro hd
      have const : (p:ℤ) ∣ (d:ℤ)*(p:ℤ)^s := (dvd_pow_self _ spos.ne').mul_left _
      have high := Int.natCast_dvd_natCast.mpr hd
      rw [castZ] at high
      have toC := Int.dvd_sub high const
      have cd : (p:ℤ) ∣ c := by simpa [y] using toC
      have bound : p ≤ c.natAbs := by
        simpa using Int.natAbs_le_of_dvd_ne_zero cd cz
      omega
    rw [if_neg cz,raw,Nat.factorization_mul (pow_ne_zero _ pr.ne_zero) z0,
      Finsupp.add_apply,Nat.factorization_pow_self pr,Nat.factorization_eq_zero_of_not_dvd none,add_zero]

theorem quadratic_prime_paid {p n i s d w : ℕ} {c : ℤ} (pr : p.Prime)
    (spos : 0 < s) (offset : i ≤ w) (live : w < n) (short : w < p)
    (small : 2*(i+c.natAbs+d) < p)
    (repr : (n:ℤ)=i+c*(p:ℤ)^s+d*(p:ℤ)^(2*s)) :
    (n.descFactorial (w+1)).factorization p ≤ n.centralBinom.factorization p ↔ c < 0 := by
  obtain ⟨anchor,ac⟩ := quadratic_anchor pr spos (by omega) small repr
  have size : p ≤ p^s := by
    simpa using pow_le_pow_right₀ pr.one_lt.le (show 1 ≤ s by omega)
  let j := w-i
  have jN : j < n-i := by dsimp [j]; omega
  have nx : n-i+i=n := by omega
  have wx : i+j=w := by dsimp [j]; omega
  have demand := Erdos396PowerShift.window_demand pr (e:=s) (i:=i) jN anchor
    (show i+j < p^s by rw [wx]; exact short.trans_le size)
  rw [nx,wx,ac] at demand
  have zero (x : ℕ) (hx : x < p) : x.factorial.factorization p=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hd => (Nat.not_le_of_lt hx) (pr.dvd_factorial.mp hd))
  rw [zero i (by omega),zero j (by dsimp [j]; omega),add_zero,add_zero] at demand
  rw [demand,quadratic_valuation pr spos small repr]
  by_cases neg : c < 0
  · simp [neg,show c ≠ 0 by omega]
  · by_cases eq : c=0 <;> simp [neg,eq] <;> omega

end Erdos396SignedCarry

#print axioms Erdos396SignedCarry.quadratic_anchor
#print axioms Erdos396SignedCarry.quadratic_prime_paid
