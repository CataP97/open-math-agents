import Mathlib
import Erdos1052PocklingtonPow

/-! Lucas certificates and low-layer factors at eight later depths. -/

namespace Erdos1052LaterDepth

open Erdos1052Pocklington

def LowPrime (k p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ p ∣ 65537 ^ (2 ^ k) + 1 ∧ ¬ 2 ^ (k + 16) ∣ p - 1

private theorem layer_divides {p k : ℕ}
    (zero : (65537 : ZMod p) ^ (2 ^ k) + 1 = 0) :
    p ∣ 65537 ^ (2 ^ k) + 1 := by
  exact (ZMod.natCast_eq_zero_iff _ p).mp (by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using zero)

private theorem prime_786433 : Nat.Prime 786433 := by
  apply lucas_primality 786433 (10 : ZMod 786433)
  · exact pow_eq_of_modularPow (n := 786433) (a := 10) (bits := 20) (exponent := 786432) (residue := 1) (by decide) (by decide +kernel)
  · intro r hr hd
    rw [show 786433 - 1 = [2^18, 3^1].prod by decide] at hd
    obtain ⟨x, hx, hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp
        (hr.dvd_of_dvd_pow hrx)
      subst r
      change (10 : ZMod 786433) ^ 393216 ≠ 1
      have power : (10 : ZMod 786433) ^ 393216 = 786432 :=
        pow_eq_of_modularPow (n := 786433) (a := 10) (bits := 19) (exponent := 393216) (residue := 786432) (by decide) (by decide +kernel)
      rw [power]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp
        (hr.dvd_of_dvd_pow hrx)
      subst r
      change (10 : ZMod 786433) ^ 262144 ≠ 1
      have power : (10 : ZMod 786433) ^ 262144 = 392448 :=
        pow_eq_of_modularPow (n := 786433) (a := 10) (bits := 19) (exponent := 262144) (residue := 392448) (by decide) (by decide +kernel)
      rw [power]
      decide +kernel

theorem depth_17 : LowPrime 17 786433 ∧ Nat.Prime 11 ∧ 11 ∣ 786433 + 1 := by
  refine ⟨⟨prime_786433, by decide, ?_, by decide⟩, by norm_num, by decide⟩
  apply layer_divides
  change (65537 : ZMod 786433) ^ 131072 + 1 = 0
  have power : (65537 : ZMod 786433) ^ 131072 = 786432 :=
    pow_eq_of_modularPow (n := 786433) (a := 65537) (bits := 18) (exponent := 131072) (residue := 786432) (by decide) (by decide +kernel)
  rw [power]
  decide +kernel

private theorem prime_2967994369 : Nat.Prime 2967994369 := by
  apply lucas_primality 2967994369 (13 : ZMod 2967994369)
  · exact pow_eq_of_modularPow (n := 2967994369) (a := 13) (bits := 32) (exponent := 2967994368) (residue := 1) (by decide) (by decide +kernel)
  · intro r hr hd
    rw [show 2967994369 - 1 = [2^19, 3^2, 17^1, 37^1].prod by decide] at hd
    obtain ⟨x, hx, hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp
        (hr.dvd_of_dvd_pow hrx)
      subst r
      change (13 : ZMod 2967994369) ^ 1483997184 ≠ 1
      have power : (13 : ZMod 2967994369) ^ 1483997184 = 2967994368 :=
        pow_eq_of_modularPow (n := 2967994369) (a := 13) (bits := 31) (exponent := 1483997184) (residue := 2967994368) (by decide) (by decide +kernel)
      rw [power]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp
        (hr.dvd_of_dvd_pow hrx)
      subst r
      change (13 : ZMod 2967994369) ^ 989331456 ≠ 1
      have power : (13 : ZMod 2967994369) ^ 989331456 = 1013753629 :=
        pow_eq_of_modularPow (n := 2967994369) (a := 13) (bits := 30) (exponent := 989331456) (residue := 1013753629) (by decide) (by decide +kernel)
      rw [power]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 17)).mp
        (hr.dvd_of_dvd_pow hrx)
      subst r
      change (13 : ZMod 2967994369) ^ 174587904 ≠ 1
      have power : (13 : ZMod 2967994369) ^ 174587904 = 1192984178 :=
        pow_eq_of_modularPow (n := 2967994369) (a := 13) (bits := 28) (exponent := 174587904) (residue := 1192984178) (by decide) (by decide +kernel)
      rw [power]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 37)).mp
        (hr.dvd_of_dvd_pow hrx)
      subst r
      change (13 : ZMod 2967994369) ^ 80216064 ≠ 1
      have power : (13 : ZMod 2967994369) ^ 80216064 = 2243883654 :=
        pow_eq_of_modularPow (n := 2967994369) (a := 13) (bits := 27) (exponent := 80216064) (residue := 2243883654) (by decide) (by decide +kernel)
      rw [power]
      decide +kernel

theorem depth_18 : LowPrime 18 2967994369 ∧ Nat.Prime 5 ∧ 5 ∣ 2967994369 + 1 := by
  refine ⟨⟨prime_2967994369, by decide, ?_, by decide⟩, by norm_num, by decide⟩
  apply layer_divides
  change (65537 : ZMod 2967994369) ^ 262144 + 1 = 0
  have power : (65537 : ZMod 2967994369) ^ 262144 = 2967994368 :=
    pow_eq_of_modularPow (n := 2967994369) (a := 65537) (bits := 19) (exponent := 262144) (residue := 2967994368) (by decide) (by decide +kernel)
  rw [power]
  decide +kernel

private theorem prime_211812353 : Nat.Prime 211812353 := by
  apply lucas_primality 211812353 (3 : ZMod 211812353)
  · exact pow_eq_of_modularPow (n := 211812353) (a := 3) (bits := 28) (exponent := 211812352) (residue := 1) (by decide) (by decide +kernel)
  · intro r hr hd
    rw [show 211812353 - 1 = [2^21, 101^1].prod by decide] at hd
    obtain ⟨x, hx, hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp
        (hr.dvd_of_dvd_pow hrx)
      subst r
      change (3 : ZMod 211812353) ^ 105906176 ≠ 1
      have power : (3 : ZMod 211812353) ^ 105906176 = 211812352 :=
        pow_eq_of_modularPow (n := 211812353) (a := 3) (bits := 27) (exponent := 105906176) (residue := 211812352) (by decide) (by decide +kernel)
      rw [power]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 101)).mp
        (hr.dvd_of_dvd_pow hrx)
      subst r
      change (3 : ZMod 211812353) ^ 2097152 ≠ 1
      have power : (3 : ZMod 211812353) ^ 2097152 = 49006857 :=
        pow_eq_of_modularPow (n := 211812353) (a := 3) (bits := 22) (exponent := 2097152) (residue := 49006857) (by decide) (by decide +kernel)
      rw [power]
      decide +kernel

theorem depth_20 : LowPrime 20 211812353 ∧ Nat.Prime 3 ∧ 3 ∣ 211812353 + 1 := by
  refine ⟨⟨prime_211812353, by decide, ?_, by decide⟩, by norm_num, by decide⟩
  apply layer_divides
  change (65537 : ZMod 211812353) ^ 1048576 + 1 = 0
  have power : (65537 : ZMod 211812353) ^ 1048576 = 211812352 :=
    pow_eq_of_modularPow (n := 211812353) (a := 65537) (bits := 21) (exponent := 1048576) (residue := 211812352) (by decide) (by decide +kernel)
  rw [power]
  decide +kernel

private theorem prime_3238002689 : Nat.Prime 3238002689 := by
  apply lucas_primality 3238002689 (3 : ZMod 3238002689)
  · exact pow_eq_of_modularPow (n := 3238002689) (a := 3) (bits := 32) (exponent := 3238002688) (residue := 1) (by decide) (by decide +kernel)
  · intro r hr hd
    rw [show 3238002689 - 1 = [2^24, 193^1].prod by decide] at hd
    obtain ⟨x, hx, hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp
        (hr.dvd_of_dvd_pow hrx)
      subst r
      change (3 : ZMod 3238002689) ^ 1619001344 ≠ 1
      have power : (3 : ZMod 3238002689) ^ 1619001344 = 3238002688 :=
        pow_eq_of_modularPow (n := 3238002689) (a := 3) (bits := 31) (exponent := 1619001344) (residue := 3238002688) (by decide) (by decide +kernel)
      rw [power]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 193)).mp
        (hr.dvd_of_dvd_pow hrx)
      subst r
      change (3 : ZMod 3238002689) ^ 16777216 ≠ 1
      have power : (3 : ZMod 3238002689) ^ 16777216 = 1734487440 :=
        pow_eq_of_modularPow (n := 3238002689) (a := 3) (bits := 25) (exponent := 16777216) (residue := 1734487440) (by decide) (by decide +kernel)
      rw [power]
      decide +kernel

theorem depth_23 : LowPrime 23 3238002689 ∧ Nat.Prime 3 ∧ 3 ∣ 3238002689 + 1 := by
  refine ⟨⟨prime_3238002689, by decide, ?_, by decide⟩, by norm_num, by decide⟩
  apply layer_divides
  change (65537 : ZMod 3238002689) ^ 8388608 + 1 = 0
  have power : (65537 : ZMod 3238002689) ^ 8388608 = 3238002688 :=
    pow_eq_of_modularPow (n := 3238002689) (a := 65537) (bits := 24) (exponent := 8388608) (residue := 3238002688) (by decide) (by decide +kernel)
  rw [power]
  decide +kernel

private theorem prime_5871690055681 : Nat.Prime 5871690055681 := by
  apply lucas_primality 5871690055681 (26 : ZMod 5871690055681)
  · exact pow_eq_of_modularPow (n := 5871690055681) (a := 26) (bits := 43) (exponent := 5871690055680) (residue := 1) (by decide) (by decide +kernel)
  · intro r hr hd
    rw [show 5871690055681 - 1 = [2^26, 3^1, 5^1, 19^1, 307^1].prod by decide] at hd
    obtain ⟨x, hx, hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp
        (hr.dvd_of_dvd_pow hrx)
      subst r
      change (26 : ZMod 5871690055681) ^ 2935845027840 ≠ 1
      have power : (26 : ZMod 5871690055681) ^ 2935845027840 = 5871690055680 :=
        pow_eq_of_modularPow (n := 5871690055681) (a := 26) (bits := 42) (exponent := 2935845027840) (residue := 5871690055680) (by decide) (by decide +kernel)
      rw [power]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp
        (hr.dvd_of_dvd_pow hrx)
      subst r
      change (26 : ZMod 5871690055681) ^ 1957230018560 ≠ 1
      have power : (26 : ZMod 5871690055681) ^ 1957230018560 = 4620025342961 :=
        pow_eq_of_modularPow (n := 5871690055681) (a := 26) (bits := 41) (exponent := 1957230018560) (residue := 4620025342961) (by decide) (by decide +kernel)
      rw [power]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp
        (hr.dvd_of_dvd_pow hrx)
      subst r
      change (26 : ZMod 5871690055681) ^ 1174338011136 ≠ 1
      have power : (26 : ZMod 5871690055681) ^ 1174338011136 = 822530796003 :=
        pow_eq_of_modularPow (n := 5871690055681) (a := 26) (bits := 41) (exponent := 1174338011136) (residue := 822530796003) (by decide) (by decide +kernel)
      rw [power]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 19)).mp
        (hr.dvd_of_dvd_pow hrx)
      subst r
      change (26 : ZMod 5871690055681) ^ 309036318720 ≠ 1
      have power : (26 : ZMod 5871690055681) ^ 309036318720 = 5703598723177 :=
        pow_eq_of_modularPow (n := 5871690055681) (a := 26) (bits := 39) (exponent := 309036318720) (residue := 5703598723177) (by decide) (by decide +kernel)
      rw [power]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 307)).mp
        (hr.dvd_of_dvd_pow hrx)
      subst r
      change (26 : ZMod 5871690055681) ^ 19126026240 ≠ 1
      have power : (26 : ZMod 5871690055681) ^ 19126026240 = 28240945938 :=
        pow_eq_of_modularPow (n := 5871690055681) (a := 26) (bits := 35) (exponent := 19126026240) (residue := 28240945938) (by decide) (by decide +kernel)
      rw [power]
      decide +kernel

theorem depth_25 : LowPrime 25 5871690055681 ∧ Nat.Prime 11 ∧ 11 ∣ 5871690055681 + 1 := by
  refine ⟨⟨prime_5871690055681, by decide, ?_, by decide⟩, by norm_num, by decide⟩
  apply layer_divides
  change (65537 : ZMod 5871690055681) ^ 33554432 + 1 = 0
  have power : (65537 : ZMod 5871690055681) ^ 33554432 = 5871690055680 :=
    pow_eq_of_modularPow (n := 5871690055681) (a := 65537) (bits := 26) (exponent := 33554432) (residue := 5871690055680) (by decide) (by decide +kernel)
  rw [power]
  decide +kernel

private theorem prime_12454868287489 : Nat.Prime 12454868287489 := by
  apply lucas_primality 12454868287489 (21 : ZMod 12454868287489)
  · exact pow_eq_of_modularPow (n := 12454868287489) (a := 21) (bits := 44) (exponent := 12454868287488) (residue := 1) (by decide) (by decide +kernel)
  · intro r hr hd
    rw [show 12454868287489 - 1 = [2^29, 3^1, 11^1, 19^1, 37^1].prod by decide] at hd
    obtain ⟨x, hx, hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp
        (hr.dvd_of_dvd_pow hrx)
      subst r
      change (21 : ZMod 12454868287489) ^ 6227434143744 ≠ 1
      have power : (21 : ZMod 12454868287489) ^ 6227434143744 = 12454868287488 :=
        pow_eq_of_modularPow (n := 12454868287489) (a := 21) (bits := 43) (exponent := 6227434143744) (residue := 12454868287488) (by decide) (by decide +kernel)
      rw [power]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp
        (hr.dvd_of_dvd_pow hrx)
      subst r
      change (21 : ZMod 12454868287489) ^ 4151622762496 ≠ 1
      have power : (21 : ZMod 12454868287489) ^ 4151622762496 = 9861963243592 :=
        pow_eq_of_modularPow (n := 12454868287489) (a := 21) (bits := 42) (exponent := 4151622762496) (residue := 9861963243592) (by decide) (by decide +kernel)
      rw [power]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 11)).mp
        (hr.dvd_of_dvd_pow hrx)
      subst r
      change (21 : ZMod 12454868287489) ^ 1132260753408 ≠ 1
      have power : (21 : ZMod 12454868287489) ^ 1132260753408 = 10686146774959 :=
        pow_eq_of_modularPow (n := 12454868287489) (a := 21) (bits := 41) (exponent := 1132260753408) (residue := 10686146774959) (by decide) (by decide +kernel)
      rw [power]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 19)).mp
        (hr.dvd_of_dvd_pow hrx)
      subst r
      change (21 : ZMod 12454868287489) ^ 655519383552 ≠ 1
      have power : (21 : ZMod 12454868287489) ^ 655519383552 = 7699957318780 :=
        pow_eq_of_modularPow (n := 12454868287489) (a := 21) (bits := 40) (exponent := 655519383552) (residue := 7699957318780) (by decide) (by decide +kernel)
      rw [power]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 37)).mp
        (hr.dvd_of_dvd_pow hrx)
      subst r
      change (21 : ZMod 12454868287489) ^ 336618061824 ≠ 1
      have power : (21 : ZMod 12454868287489) ^ 336618061824 = 7800000282937 :=
        pow_eq_of_modularPow (n := 12454868287489) (a := 21) (bits := 39) (exponent := 336618061824) (residue := 7800000282937) (by decide) (by decide +kernel)
      rw [power]
      decide +kernel

theorem depth_28 : LowPrime 28 12454868287489 ∧ Nat.Prime 5 ∧ 5 ∣ 12454868287489 + 1 := by
  refine ⟨⟨prime_12454868287489, by decide, ?_, by decide⟩, by norm_num, by decide⟩
  apply layer_divides
  change (65537 : ZMod 12454868287489) ^ 268435456 + 1 = 0
  have power : (65537 : ZMod 12454868287489) ^ 268435456 = 12454868287488 :=
    pow_eq_of_modularPow (n := 12454868287489) (a := 65537) (bits := 29) (exponent := 268435456) (residue := 12454868287488) (by decide) (by decide +kernel)
  rw [power]
  decide +kernel

private theorem prime_1288490188801 : Nat.Prime 1288490188801 := by
  apply lucas_primality 1288490188801 (11 : ZMod 1288490188801)
  · exact pow_eq_of_modularPow (n := 1288490188801) (a := 11) (bits := 41) (exponent := 1288490188800) (residue := 1) (by decide) (by decide +kernel)
  · intro r hr hd
    rw [show 1288490188801 - 1 = [2^34, 3^1, 5^2].prod by decide] at hd
    obtain ⟨x, hx, hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp
        (hr.dvd_of_dvd_pow hrx)
      subst r
      change (11 : ZMod 1288490188801) ^ 644245094400 ≠ 1
      have power : (11 : ZMod 1288490188801) ^ 644245094400 = 1288490188800 :=
        pow_eq_of_modularPow (n := 1288490188801) (a := 11) (bits := 40) (exponent := 644245094400) (residue := 1288490188800) (by decide) (by decide +kernel)
      rw [power]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp
        (hr.dvd_of_dvd_pow hrx)
      subst r
      change (11 : ZMod 1288490188801) ^ 429496729600 ≠ 1
      have power : (11 : ZMod 1288490188801) ^ 429496729600 = 644246077440 :=
        pow_eq_of_modularPow (n := 1288490188801) (a := 11) (bits := 39) (exponent := 429496729600) (residue := 644246077440) (by decide) (by decide +kernel)
      rw [power]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp
        (hr.dvd_of_dvd_pow hrx)
      subst r
      change (11 : ZMod 1288490188801) ^ 257698037760 ≠ 1
      have power : (11 : ZMod 1288490188801) ^ 257698037760 = 1087217539268 :=
        pow_eq_of_modularPow (n := 1288490188801) (a := 11) (bits := 38) (exponent := 257698037760) (residue := 1087217539268) (by decide) (by decide +kernel)
      rw [power]
      decide +kernel

theorem depth_32 : LowPrime 32 1288490188801 ∧ Nat.Prime 101 ∧ 101 ∣ 1288490188801 + 1 := by
  refine ⟨⟨prime_1288490188801, by decide, ?_, by decide⟩, by norm_num, by decide⟩
  apply layer_divides
  change (65537 : ZMod 1288490188801) ^ 4294967296 + 1 = 0
  have power : (65537 : ZMod 1288490188801) ^ 4294967296 = 1288490188800 :=
    pow_eq_of_modularPow (n := 1288490188801) (a := 65537) (bits := 33) (exponent := 4294967296) (residue := 1288490188800) (by decide) (by decide +kernel)
  rw [power]
  decide +kernel

private theorem prime_39582418599937 : Nat.Prime 39582418599937 := by
  apply lucas_primality 39582418599937 (5 : ZMod 39582418599937)
  · exact pow_eq_of_modularPow (n := 39582418599937) (a := 5) (bits := 46) (exponent := 39582418599936) (residue := 1) (by decide) (by decide +kernel)
  · intro r hr hd
    rw [show 39582418599937 - 1 = [2^42, 3^2].prod by decide] at hd
    obtain ⟨x, hx, hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp
        (hr.dvd_of_dvd_pow hrx)
      subst r
      change (5 : ZMod 39582418599937) ^ 19791209299968 ≠ 1
      have power : (5 : ZMod 39582418599937) ^ 19791209299968 = 39582418599936 :=
        pow_eq_of_modularPow (n := 39582418599937) (a := 5) (bits := 45) (exponent := 19791209299968) (residue := 39582418599936) (by decide) (by decide +kernel)
      rw [power]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp
        (hr.dvd_of_dvd_pow hrx)
      subst r
      change (5 : ZMod 39582418599937) ^ 13194139533312 ≠ 1
      have power : (5 : ZMod 39582418599937) ^ 13194139533312 = 19800872977920 :=
        pow_eq_of_modularPow (n := 39582418599937) (a := 5) (bits := 44) (exponent := 13194139533312) (residue := 19800872977920) (by decide) (by decide +kernel)
      rw [power]
      decide +kernel

theorem depth_36 : LowPrime 36 39582418599937 ∧ Nat.Prime 163 ∧ 163 ∣ 39582418599937 + 1 := by
  refine ⟨⟨prime_39582418599937, by decide, ?_, by decide⟩, by norm_num, by decide⟩
  apply layer_divides
  change (65537 : ZMod 39582418599937) ^ 68719476736 + 1 = 0
  have power : (65537 : ZMod 39582418599937) ^ 68719476736 = 39582418599936 :=
    pow_eq_of_modularPow (n := 39582418599937) (a := 65537) (bits := 37) (exponent := 68719476736) (residue := 39582418599936) (by decide) (by decide +kernel)
  rw [power]
  decide +kernel

end Erdos1052LaterDepth

#print axioms Erdos1052LaterDepth.depth_17
#print axioms Erdos1052LaterDepth.depth_18
#print axioms Erdos1052LaterDepth.depth_20
#print axioms Erdos1052LaterDepth.depth_23
#print axioms Erdos1052LaterDepth.depth_25
#print axioms Erdos1052LaterDepth.depth_28
#print axioms Erdos1052LaterDepth.depth_32
#print axioms Erdos1052LaterDepth.depth_36
