import Erdos1052Pocklington
import Mathlib

/-! Checked primality and modular orders for both factors of the sixth Fermat number. -/

namespace Erdos1052FermatSix

open Erdos1052Pocklington

abbrev P : ℕ := 274177
abbrev Q : ℕ := 67280421310721

theorem primeP : P.Prime := by norm_num [P]

set_option maxRecDepth 4096 in
private theorem prime2998279 : Nat.Prime 2998279 := by norm_num

private theorem prime373 : Nat.Prime 373 := by norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem primeQ : Q.Prime := by
  refine prime_from_partial_factor_list ((274177 : ℕ) : ZMod Q)
    [(2998279,1),(373,1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ ?_ ?_
  · intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl
    · exact prime2998279
    · exact prime373
  · exact pow_eq_of_modularPow (n:=67280421310721) (a:=274177) (exponent:=67280421310720) (bits:=46) (residue:=1)
      (by decide +kernel) (by decide +kernel)
  · intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl
    · have h : ((274177 : ℕ) : ZMod Q)^22439680 = ((28601055038770 : ℕ) : ZMod Q) :=
        pow_eq_of_modularPow (n:=67280421310721) (a:=274177) (exponent:=22439680) (bits:=25) (residue:=28601055038770)
          (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue h (by decide +kernel) (by decide +kernel)
    · have h : ((274177 : ℕ) : ZMod Q)^180376464640 = ((58712357484220 : ℕ) : ZMod Q) :=
        pow_eq_of_modularPow (n:=67280421310721) (a:=274177) (exponent:=180376464640) (bits:=38) (residue:=58712357484220)
          (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue h (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem order_P_mod_Q : orderOf ((274177 : ℕ) : ZMod 67280421310721) = 67280421310720 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide +kernel) ?_ ?_
  · exact pow_eq_of_modularPow (n:=67280421310721) (a:=274177) (exponent:=67280421310720) (bits:=46) (residue:=1)
      (by decide +kernel) (by decide +kernel)
  · intro r hp hd
    rw [show 67280421310720 = 2^8*5*47*373*2998279 by decide +kernel] at hd

    have hpow (b k : ℕ) (hk : k ≠ 0) : r ∣ b^k ↔ r ∣ b :=
      ⟨hp.dvd_of_dvd_pow,fun h => h.trans (dvd_pow_self _ hk)⟩
    simp only [hp.dvd_mul, hpow 2 8 (by decide), Nat.prime_dvd_prime_iff_eq hp (Nat.prime_two),
      Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 47),
      Nat.prime_dvd_prime_iff_eq hp (prime373),
      Nat.prime_dvd_prime_iff_eq hp (prime2998279)] at hd
    rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl)
    · change ((274177 : ℕ) : ZMod 67280421310721)^33640210655360 ≠ 1
      rw [pow_eq_of_modularPow (n:=67280421310721) (a:=274177) (exponent:=33640210655360) (bits:=45) (residue:=67280421310720)
      (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · change ((274177 : ℕ) : ZMod 67280421310721)^13456084262144 ≠ 1
      rw [pow_eq_of_modularPow (n:=67280421310721) (a:=274177) (exponent:=13456084262144) (bits:=44) (residue:=8348471219631)
      (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · change ((274177 : ℕ) : ZMod 67280421310721)^1431498325760 ≠ 1
      rw [pow_eq_of_modularPow (n:=67280421310721) (a:=274177) (exponent:=1431498325760) (bits:=41) (residue:=42640464780278)
      (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · change ((274177 : ℕ) : ZMod 67280421310721)^180376464640 ≠ 1
      rw [pow_eq_of_modularPow (n:=67280421310721) (a:=274177) (exponent:=180376464640) (bits:=38) (residue:=58712357484220)
      (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · change ((274177 : ℕ) : ZMod 67280421310721)^22439680 ≠ 1
      rw [pow_eq_of_modularPow (n:=67280421310721) (a:=274177) (exponent:=22439680) (bits:=25) (residue:=28601055038770)
      (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem order_Q_mod_P : orderOf ((67280421310721 : ℕ) : ZMod 274177) = 274176 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide +kernel) ?_ ?_
  · exact pow_eq_of_modularPow (n:=274177) (a:=67280421310721) (exponent:=274176) (bits:=19) (residue:=1)
      (by decide +kernel) (by decide +kernel)
  · intro r hp hd
    rw [show 274176 = 2^8*3^2*7*17 by decide +kernel] at hd

    have hpow (b k : ℕ) (hk : k ≠ 0) : r ∣ b^k ↔ r ∣ b :=
      ⟨hp.dvd_of_dvd_pow,fun h => h.trans (dvd_pow_self _ hk)⟩
    simp only [hp.dvd_mul, hpow 2 8 (by decide), hpow 3 2 (by decide), Nat.prime_dvd_prime_iff_eq hp (Nat.prime_two),
      Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17)] at hd
    rcases hd with (((rfl | rfl) | rfl) | rfl)
    · change ((67280421310721 : ℕ) : ZMod 274177)^137088 ≠ 1
      rw [pow_eq_of_modularPow (n:=274177) (a:=67280421310721) (exponent:=137088) (bits:=18) (residue:=274176)
      (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · change ((67280421310721 : ℕ) : ZMod 274177)^91392 ≠ 1
      rw [pow_eq_of_modularPow (n:=274177) (a:=67280421310721) (exponent:=91392) (bits:=17) (residue:=135453)
      (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · change ((67280421310721 : ℕ) : ZMod 274177)^39168 ≠ 1
      rw [pow_eq_of_modularPow (n:=274177) (a:=67280421310721) (exponent:=39168) (bits:=16) (residue:=2009)
      (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · change ((67280421310721 : ℕ) : ZMod 274177)^16128 ≠ 1
      rw [pow_eq_of_modularPow (n:=274177) (a:=67280421310721) (exponent:=16128) (bits:=14) (residue:=50178)
      (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem P_half_neg : ((274177 : ℕ) : ZMod 67280421310721)^33640210655360 = -1 := by
  rw [pow_eq_of_modularPow (n:=67280421310721) (a:=274177) (exponent:=33640210655360) (bits:=45) (residue:=67280421310720)
      (by decide +kernel) (by decide +kernel)]
  have h : ((67280421310721 : ℕ) : ZMod 67280421310721) = 0 := ZMod.natCast_self 67280421310721
  rw [show (67280421310720:ℕ) = 67280421310721-1 by decide, Nat.cast_sub (by decide : 1 ≤ 67280421310721),h,Nat.cast_one,zero_sub]

theorem Q_half_neg : ((67280421310721 : ℕ) : ZMod 274177)^137088 = -1 := by
  rw [pow_eq_of_modularPow (n:=274177) (a:=67280421310721) (exponent:=137088) (bits:=18) (residue:=274176)
      (by decide +kernel) (by decide +kernel)]
  have h : ((274177 : ℕ) : ZMod 274177) = 0 := ZMod.natCast_self 274177
  rw [show (274176:ℕ) = 274177-1 by decide, Nat.cast_sub (by decide : 1 ≤ 274177),h,Nat.cast_one,zero_sub]

theorem P_forbidden_half : ((274177 : ℕ) : ZMod 14081)^640 = -1 := by
  rw [pow_eq_of_modularPow (n:=14081) (a:=274177) (exponent:=640) (bits:=10) (residue:=14080)
      (by decide +kernel) (by decide +kernel)]
  have h : ((14081 : ℕ) : ZMod 14081) = 0 := ZMod.natCast_self 14081
  rw [show (14080:ℕ) = 14081-1 by decide, Nat.cast_sub (by decide : 1 ≤ 14081),h,Nat.cast_one,zero_sub]

theorem Q_forbidden_half : ((67280421310721 : ℕ) : ZMod 10753)^896 = -1 := by
  rw [pow_eq_of_modularPow (n:=10753) (a:=67280421310721) (exponent:=896) (bits:=10) (residue:=10752)
      (by decide +kernel) (by decide +kernel)]
  have h : ((10753 : ℕ) : ZMod 10753) = 0 := ZMod.natCast_self 10753
  rw [show (10752:ℕ) = 10753-1 by decide, Nat.cast_sub (by decide : 1 ≤ 10753),h,Nat.cast_one,zero_sub]

#print axioms primeP
#print axioms primeQ
#print axioms order_P_mod_Q
#print axioms order_Q_mod_P
#print axioms P_half_neg
#print axioms Q_half_neg
#print axioms P_forbidden_half
#print axioms Q_forbidden_half

end Erdos1052FermatSix
