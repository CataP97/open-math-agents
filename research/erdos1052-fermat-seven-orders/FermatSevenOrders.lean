import FermatPrimes
import CrossExclusion

/-! Full multiplicative orders for the factors of the seventh Fermat number. -/

namespace Erdos1052FermatSeven

open Erdos1052Pocklington
open Erdos1052FermatSix (shift_odd_multiple divisor_from_modular_certificate)
open private odd_multiple_of_neg_power cast_divides_succ from CrossExclusion

abbrev P : ℕ := 59649589127497217
abbrev Q : ℕ := 5704689200685129054721

theorem primeP : P.Prime := Erdos1052FermatPrimes.prime_59649589127497217
theorem primeQ : Q.Prime := Erdos1052FermatPrimes.prime_5704689200685129054721

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

theorem order_P_mod_Q : orderOf ((59649589127497217 : ℕ):ZMod 5704689200685129054721)=5704689200685129054720 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide +kernel) ?_ ?_
  · exact pow_eq_of_modularPow (n:=5704689200685129054721) (a:=59649589127497217) (exponent:=5704689200685129054720) (bits:=73) (residue:=1)
        (by decide +kernel) (by decide +kernel)
  · intro r hp hd
    rw [show 5704689200685129054720=2^9*3^5*5*12497*733803839347 by decide +kernel] at hd
    have pow_dvd (b k : ℕ) (hk : k≠0) : r∣b^k ↔ r∣b :=
      ⟨hp.dvd_of_dvd_pow,fun h => h.trans (dvd_pow_self _ hk)⟩
    simp only [hp.dvd_mul,pow_dvd 2 9 (by decide),pow_dvd 3 5 (by decide),
      Nat.prime_dvd_prime_iff_eq hp (Erdos1052FermatPrimes.prime_2),
      Nat.prime_dvd_prime_iff_eq hp (Erdos1052FermatPrimes.prime_3),
      Nat.prime_dvd_prime_iff_eq hp (Erdos1052FermatPrimes.prime_5),
      Nat.prime_dvd_prime_iff_eq hp (Erdos1052FermatPrimes.prime_12497),
      Nat.prime_dvd_prime_iff_eq hp (Erdos1052FermatPrimes.prime_733803839347)] at hd
    rcases hd with (((rfl | rfl) | rfl) | rfl) | rfl
    · change ((59649589127497217:ℕ):ZMod 5704689200685129054721)^2852344600342564527360≠1
      rw [pow_eq_of_modularPow (n:=5704689200685129054721) (a:=59649589127497217) (exponent:=2852344600342564527360) (bits:=72) (residue:=5704689200685129054720)
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · change ((59649589127497217:ℕ):ZMod 5704689200685129054721)^1901563066895043018240≠1
      rw [pow_eq_of_modularPow (n:=5704689200685129054721) (a:=59649589127497217) (exponent:=1901563066895043018240) (bits:=71) (residue:=2079877874432748107725)
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · change ((59649589127497217:ℕ):ZMod 5704689200685129054721)^1140937840137025810944≠1
      rw [pow_eq_of_modularPow (n:=5704689200685129054721) (a:=59649589127497217) (exponent:=1140937840137025810944) (bits:=70) (residue:=5565453435745339352613)
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · change ((59649589127497217:ℕ):ZMod 5704689200685129054721)^456484692380981760≠1
      rw [pow_eq_of_modularPow (n:=5704689200685129054721) (a:=59649589127497217) (exponent:=456484692380981760) (bits:=59) (residue:=1428589292460974342364)
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · change ((59649589127497217:ℕ):ZMod 5704689200685129054721)^7774133760≠1
      rw [pow_eq_of_modularPow (n:=5704689200685129054721) (a:=59649589127497217) (exponent:=7774133760) (bits:=33) (residue:=107437875639986498886)
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem half_P_mod_Q : ((59649589127497217:ℕ):ZMod 5704689200685129054721)^2852344600342564527360= -1 := by
  rw [pow_eq_of_modularPow (n:=5704689200685129054721) (a:=59649589127497217) (exponent:=2852344600342564527360) (bits:=72) (residue:=5704689200685129054720)
        (by decide +kernel) (by decide +kernel)]
  decide +kernel

theorem order_Q_mod_P : orderOf ((5704689200685129054721 : ℕ):ZMod 59649589127497217)=59649589127497216 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide +kernel) ?_ ?_
  · exact pow_eq_of_modularPow (n:=59649589127497217) (a:=5704689200685129054721) (exponent:=59649589127497216) (bits:=56) (residue:=1)
        (by decide +kernel) (by decide +kernel)
  · intro r hp hd
    rw [show 59649589127497216=2^9*116503103764643 by decide +kernel] at hd
    have pow_dvd (b k : ℕ) (hk : k≠0) : r∣b^k ↔ r∣b :=
      ⟨hp.dvd_of_dvd_pow,fun h => h.trans (dvd_pow_self _ hk)⟩
    simp only [hp.dvd_mul,pow_dvd 2 9 (by decide),
      Nat.prime_dvd_prime_iff_eq hp (Erdos1052FermatPrimes.prime_2),
      Nat.prime_dvd_prime_iff_eq hp (Erdos1052FermatPrimes.prime_116503103764643)] at hd
    rcases hd with rfl | rfl
    · change ((5704689200685129054721:ℕ):ZMod 59649589127497217)^29824794563748608≠1
      rw [pow_eq_of_modularPow (n:=59649589127497217) (a:=5704689200685129054721) (exponent:=29824794563748608) (bits:=55) (residue:=59649589127497216)
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · change ((5704689200685129054721:ℕ):ZMod 59649589127497217)^512≠1
      rw [pow_eq_of_modularPow (n:=59649589127497217) (a:=5704689200685129054721) (exponent:=512) (bits:=10) (residue:=45672487111682963)
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem half_Q_mod_P : ((5704689200685129054721:ℕ):ZMod 59649589127497217)^29824794563748608= -1 := by
  rw [pow_eq_of_modularPow (n:=59649589127497217) (a:=5704689200685129054721) (exponent:=29824794563748608) (bits:=55) (residue:=59649589127497216)
        (by decide +kernel) (by decide +kernel)]
  decide +kernel

theorem P_into_Q_iff {e : ℕ} :
    Q∣P^e+1 ↔ ∃ k : ℕ, Odd k ∧ e=2852344600342564527360*k := by
  constructor
  · exact odd_multiple_of_neg_power (by decide) order_P_mod_Q half_P_mod_Q
  · rintro ⟨k,hk,rfl⟩
    exact shift_odd_multiple hk (cast_divides_succ.mpr half_P_mod_Q)

theorem Q_into_P_iff {e : ℕ} :
    P∣Q^e+1 ↔ ∃ k : ℕ, Odd k ∧ e=29824794563748608*k := by
  constructor
  · exact odd_multiple_of_neg_power (by decide) order_Q_mod_P half_Q_mod_P
  · rintro ⟨k,hk,rfl⟩
    exact shift_odd_multiple hk (cast_divides_succ.mpr half_Q_mod_P)

theorem P_into_Q_forces_15361 {e : ℕ} (h : Q∣P^e+1) : 15361∣P^e+1 := by
  obtain ⟨k,hk,rfl⟩ := P_into_Q_iff.mp h
  rw [show (2852344600342564527360:ℕ)=1280*2228394219017628537 by decide +kernel,mul_assoc]
  exact shift_odd_multiple ((by decide +kernel : Odd (2228394219017628537:ℕ)).mul hk)
    (divisor_from_modular_certificate (bits:=11) (by decide +kernel) (by decide +kernel))

#print axioms order_P_mod_Q
#print axioms order_Q_mod_P
#print axioms P_into_Q_iff
#print axioms Q_into_P_iff
#print axioms P_into_Q_forces_15361

end Erdos1052FermatSeven
