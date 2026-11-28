import Erdos1052LargePrimes
import Mathlib.Tactic.NormNum.Prime

/-! Numerical certificates for additional repeated-11 residue exclusions. -/

namespace Erdos1052ElevenResidueData

open Erdos1052Pocklington

set_option maxRecDepth 8192 in
theorem prime_2013541 : Nat.Prime 2013541 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 2013541) [(907, 1), (37, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · norm_num
    · norm_num
  · rw [show (2013541-1 : ℕ) = 2013540 by decide]
    simpa only [Nat.cast_one] using
      (pow_eq_of_modularPow (n := 2013541) (a := 2) (bits := 21) (exponent := 2013540) (residue := 1) (by decide) (by decide +kernel))
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 2013541)^((2013541-1)/907)-1)
      rw [show (2013541-1 : ℕ)/907 = 2220 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 2013541) (a := 2) (bits := 12) (exponent := 2220) (residue := 1208196) (by decide) (by decide +kernel)) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 2013541)^((2013541-1)/37)-1)
      rw [show (2013541-1 : ℕ)/37 = 54420 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 2013541) (a := 2) (bits := 16) (exponent := 54420) (residue := 229405) (by decide) (by decide +kernel)) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_2073997 : Nat.Prime 2073997 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 2073997) [(1087, 1), (53, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · norm_num
    · norm_num
  · rw [show (2073997-1 : ℕ) = 2073996 by decide]
    simpa only [Nat.cast_one] using
      (pow_eq_of_modularPow (n := 2073997) (a := 2) (bits := 21) (exponent := 2073996) (residue := 1) (by decide) (by decide +kernel))
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 2073997)^((2073997-1)/1087)-1)
      rw [show (2073997-1 : ℕ)/1087 = 1908 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 2073997) (a := 2) (bits := 11) (exponent := 1908) (residue := 124617) (by decide) (by decide +kernel)) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 2073997)^((2073997-1)/53)-1)
      rw [show (2073997-1 : ℕ)/53 = 39132 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 2073997) (a := 2) (bits := 16) (exponent := 39132) (residue := 1171006) (by decide) (by decide +kernel)) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_2317453 : Nat.Prime 2317453 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 2317453) [(617, 1), (313, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · norm_num
    · norm_num
  · rw [show (2317453-1 : ℕ) = 2317452 by decide]
    simpa only [Nat.cast_one] using
      (pow_eq_of_modularPow (n := 2317453) (a := 2) (bits := 22) (exponent := 2317452) (residue := 1) (by decide) (by decide +kernel))
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 2317453)^((2317453-1)/617)-1)
      rw [show (2317453-1 : ℕ)/617 = 3756 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 2317453) (a := 2) (bits := 12) (exponent := 3756) (residue := 2095402) (by decide) (by decide +kernel)) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 2317453)^((2317453-1)/313)-1)
      rw [show (2317453-1 : ℕ)/313 = 7404 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 2317453) (a := 2) (bits := 13) (exponent := 7404) (residue := 952260) (by decide) (by decide +kernel)) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_3567601 : Nat.Prime 3567601 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 3567601) [(991, 1), (5, 2)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · norm_num
    · norm_num
  · rw [show (3567601-1 : ℕ) = 3567600 by decide]
    simpa only [Nat.cast_one] using
      (pow_eq_of_modularPow (n := 3567601) (a := 2) (bits := 22) (exponent := 3567600) (residue := 1) (by decide) (by decide +kernel))
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 3567601)^((3567601-1)/991)-1)
      rw [show (3567601-1 : ℕ)/991 = 3600 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 3567601) (a := 2) (bits := 12) (exponent := 3600) (residue := 2728066) (by decide) (by decide +kernel)) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 3567601)^((3567601-1)/5)-1)
      rw [show (3567601-1 : ℕ)/5 = 713520 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 3567601) (a := 2) (bits := 20) (exponent := 713520) (residue := 627301) (by decide) (by decide +kernel)) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_4624381 : Nat.Prime 4624381 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 4624381) [(1117, 1), (23, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · norm_num
    · norm_num
  · rw [show (4624381-1 : ℕ) = 4624380 by decide]
    simpa only [Nat.cast_one] using
      (pow_eq_of_modularPow (n := 4624381) (a := 2) (bits := 23) (exponent := 4624380) (residue := 1) (by decide) (by decide +kernel))
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 4624381)^((4624381-1)/1117)-1)
      rw [show (4624381-1 : ℕ)/1117 = 4140 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 4624381) (a := 2) (bits := 13) (exponent := 4140) (residue := 476654) (by decide) (by decide +kernel)) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 4624381)^((4624381-1)/23)-1)
      rw [show (4624381-1 : ℕ)/23 = 201060 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 4624381) (a := 2) (bits := 18) (exponent := 201060) (residue := 2119518) (by decide) (by decide +kernel)) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_5215669 : Nat.Prime 5215669 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 5215669) [(691, 1), (37, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · norm_num
    · norm_num
  · rw [show (5215669-1 : ℕ) = 5215668 by decide]
    simpa only [Nat.cast_one] using
      (pow_eq_of_modularPow (n := 5215669) (a := 2) (bits := 23) (exponent := 5215668) (residue := 1) (by decide) (by decide +kernel))
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 5215669)^((5215669-1)/691)-1)
      rw [show (5215669-1 : ℕ)/691 = 7548 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 5215669) (a := 2) (bits := 13) (exponent := 7548) (residue := 4065439) (by decide) (by decide +kernel)) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 5215669)^((5215669-1)/37)-1)
      rw [show (5215669-1 : ℕ)/37 = 140964 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 5215669) (a := 2) (bits := 18) (exponent := 140964) (residue := 3844558) (by decide) (by decide +kernel)) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_5630533 : Nat.Prime 5630533 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 5630533) [(773, 1), (607, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · norm_num
    · norm_num
  · rw [show (5630533-1 : ℕ) = 5630532 by decide]
    simpa only [Nat.cast_one] using
      (pow_eq_of_modularPow (n := 5630533) (a := 2) (bits := 23) (exponent := 5630532) (residue := 1) (by decide) (by decide +kernel))
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 5630533)^((5630533-1)/773)-1)
      rw [show (5630533-1 : ℕ)/773 = 7284 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 5630533) (a := 2) (bits := 13) (exponent := 7284) (residue := 3978318) (by decide) (by decide +kernel)) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 5630533)^((5630533-1)/607)-1)
      rw [show (5630533-1 : ℕ)/607 = 9276 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 5630533) (a := 2) (bits := 14) (exponent := 9276) (residue := 2281254) (by decide) (by decide +kernel)) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_9248761 : Nat.Prime 9248761 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 9248761) [(1117, 1), (23, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · norm_num
    · norm_num
  · rw [show (9248761-1 : ℕ) = 9248760 by decide]
    simpa only [Nat.cast_one] using
      (pow_eq_of_modularPow (n := 9248761) (a := 2) (bits := 24) (exponent := 9248760) (residue := 1) (by decide) (by decide +kernel))
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 9248761)^((9248761-1)/1117)-1)
      rw [show (9248761-1 : ℕ)/1117 = 8280 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 9248761) (a := 2) (bits := 14) (exponent := 8280) (residue := 7600168) (by decide) (by decide +kernel)) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 9248761)^((9248761-1)/23)-1)
      rw [show (9248761-1 : ℕ)/23 = 402120 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 9248761) (a := 2) (bits := 19) (exponent := 402120) (residue := 8472696) (by decide) (by decide +kernel)) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_11027293 : Nat.Prime 11027293 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 11027293) [(1153, 1), (797, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · norm_num
    · norm_num
  · rw [show (11027293-1 : ℕ) = 11027292 by decide]
    simpa only [Nat.cast_one] using
      (pow_eq_of_modularPow (n := 11027293) (a := 2) (bits := 24) (exponent := 11027292) (residue := 1) (by decide) (by decide +kernel))
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 11027293)^((11027293-1)/1153)-1)
      rw [show (11027293-1 : ℕ)/1153 = 9564 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 11027293) (a := 2) (bits := 14) (exponent := 9564) (residue := 1198882) (by decide) (by decide +kernel)) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 11027293)^((11027293-1)/797)-1)
      rw [show (11027293-1 : ℕ)/797 = 13836 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 11027293) (a := 2) (bits := 14) (exponent := 13836) (residue := 6431695) (by decide) (by decide +kernel)) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_12352297 : Nat.Prime 12352297 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 12352297) [(659, 1), (71, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · norm_num
    · norm_num
  · rw [show (12352297-1 : ℕ) = 12352296 by decide]
    simpa only [Nat.cast_one] using
      (pow_eq_of_modularPow (n := 12352297) (a := 2) (bits := 24) (exponent := 12352296) (residue := 1) (by decide) (by decide +kernel))
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 12352297)^((12352297-1)/659)-1)
      rw [show (12352297-1 : ℕ)/659 = 18744 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 12352297) (a := 2) (bits := 15) (exponent := 18744) (residue := 11076960) (by decide) (by decide +kernel)) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 12352297)^((12352297-1)/71)-1)
      rw [show (12352297-1 : ℕ)/71 = 173976 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 12352297) (a := 2) (bits := 18) (exponent := 173976) (residue := 2132392) (by decide) (by decide +kernel)) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_12983281 : Nat.Prime 12983281 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 12983281) [(1151, 1), (47, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · norm_num
    · norm_num
  · rw [show (12983281-1 : ℕ) = 12983280 by decide]
    simpa only [Nat.cast_one] using
      (pow_eq_of_modularPow (n := 12983281) (a := 2) (bits := 24) (exponent := 12983280) (residue := 1) (by decide) (by decide +kernel))
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 12983281)^((12983281-1)/1151)-1)
      rw [show (12983281-1 : ℕ)/1151 = 11280 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 12983281) (a := 2) (bits := 14) (exponent := 11280) (residue := 4789236) (by decide) (by decide +kernel)) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 12983281)^((12983281-1)/47)-1)
      rw [show (12983281-1 : ℕ)/47 = 276240 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 12983281) (a := 2) (bits := 19) (exponent := 276240) (residue := 7697576) (by decide) (by decide +kernel)) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_16854757 : Nat.Prime 16854757 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 16854757) [(1499, 1), (937, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · norm_num
    · norm_num
  · rw [show (16854757-1 : ℕ) = 16854756 by decide]
    simpa only [Nat.cast_one] using
      (pow_eq_of_modularPow (n := 16854757) (a := 2) (bits := 25) (exponent := 16854756) (residue := 1) (by decide) (by decide +kernel))
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 16854757)^((16854757-1)/1499)-1)
      rw [show (16854757-1 : ℕ)/1499 = 11244 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 16854757) (a := 2) (bits := 14) (exponent := 11244) (residue := 14549297) (by decide) (by decide +kernel)) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 16854757)^((16854757-1)/937)-1)
      rw [show (16854757-1 : ℕ)/937 = 17988 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 16854757) (a := 2) (bits := 15) (exponent := 17988) (residue := 10344109) (by decide) (by decide +kernel)) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_21903109 : Nat.Prime 21903109 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 21903109) [(5869, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl
    · norm_num
  · rw [show (21903109-1 : ℕ) = 21903108 by decide]
    simpa only [Nat.cast_one] using
      (pow_eq_of_modularPow (n := 21903109) (a := 2) (bits := 25) (exponent := 21903108) (residue := 1) (by decide) (by decide +kernel))
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl
    · change IsUnit (((2 : ℕ) : ZMod 21903109)^((21903109-1)/5869)-1)
      rw [show (21903109-1 : ℕ)/5869 = 3732 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 21903109) (a := 2) (bits := 12) (exponent := 3732) (residue := 340191) (by decide) (by decide +kernel)) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_73016679391 : Nat.Prime 73016679391 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 73016679391) [(659, 1), (439, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · norm_num
    · norm_num
  · rw [show (73016679391-1 : ℕ) = 73016679390 by decide]
    simpa only [Nat.cast_one] using
      (pow_eq_of_modularPow (n := 73016679391) (a := 2) (bits := 37) (exponent := 73016679390) (residue := 1) (by decide) (by decide +kernel))
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 73016679391)^((73016679391-1)/659)-1)
      rw [show (73016679391-1 : ℕ)/659 = 110799210 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 73016679391) (a := 2) (bits := 27) (exponent := 110799210) (residue := 26453598941) (by decide) (by decide +kernel)) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 73016679391)^((73016679391-1)/439)-1)
      rw [show (73016679391-1 : ℕ)/439 = 166325010 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 73016679391) (a := 2) (bits := 28) (exponent := 166325010) (residue := 71443572550) (by decide) (by decide +kernel)) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_146033358781 : Nat.Prime 146033358781 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 146033358781) [(659, 1), (439, 1), (179, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · rw [show (146033358781-1 : ℕ) = 146033358780 by decide]
    simpa only [Nat.cast_one] using
      (pow_eq_of_modularPow (n := 146033358781) (a := 2) (bits := 38) (exponent := 146033358780) (residue := 1) (by decide) (by decide +kernel))
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 146033358781)^((146033358781-1)/659)-1)
      rw [show (146033358781-1 : ℕ)/659 = 221598420 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 146033358781) (a := 2) (bits := 28) (exponent := 221598420) (residue := 138425178565) (by decide) (by decide +kernel)) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 146033358781)^((146033358781-1)/439)-1)
      rw [show (146033358781-1 : ℕ)/439 = 332650020 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 146033358781) (a := 2) (bits := 29) (exponent := 332650020) (residue := 98062761175) (by decide) (by decide +kernel)) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 146033358781)^((146033358781-1)/179)-1)
      rw [show (146033358781-1 : ℕ)/179 = 815828820 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 146033358781) (a := 2) (bits := 30) (exponent := 815828820) (residue := 78809970549) (by decide) (by decide +kernel)) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_9553874627449 : Nat.Prime 9553874627449 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 9553874627449) [(24919, 1), (397, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · norm_num
    · norm_num
  · rw [show (9553874627449-1 : ℕ) = 9553874627448 by decide]
    simpa only [Nat.cast_one] using
      (pow_eq_of_modularPow (n := 9553874627449) (a := 2) (bits := 44) (exponent := 9553874627448) (residue := 1) (by decide) (by decide +kernel))
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 9553874627449)^((9553874627449-1)/24919)-1)
      rw [show (9553874627449-1 : ℕ)/24919 = 383397192 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 9553874627449) (a := 2) (bits := 29) (exponent := 383397192) (residue := 1965550355829) (by decide) (by decide +kernel)) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 9553874627449)^((9553874627449-1)/397)-1)
      rw [show (9553874627449-1 : ℕ)/397 = 24065175384 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 9553874627449) (a := 2) (bits := 35) (exponent := 24065175384) (residue := 3010881621242) (by decide) (by decide +kernel)) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_1643228707 : Nat.Prime 1643228707 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 1643228707) [(663127, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl
    · norm_num
  · rw [show (1643228707-1 : ℕ) = 1643228706 by decide]
    simpa only [Nat.cast_one] using
      (pow_eq_of_modularPow (n := 1643228707) (a := 2) (bits := 31) (exponent := 1643228706) (residue := 1) (by decide) (by decide +kernel))
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl
    · change IsUnit (((2 : ℕ) : ZMod 1643228707)^((1643228707-1)/663127)-1)
      rw [show (1643228707-1 : ℕ)/663127 = 2478 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 1643228707) (a := 2) (bits := 12) (exponent := 2478) (residue := 774532216) (by decide) (by decide +kernel)) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_6044564215380877 : Nat.Prime 6044564215380877 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 6044564215380877) [(1643228707, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl
    · exact prime_1643228707
  · rw [show (6044564215380877-1 : ℕ) = 6044564215380876 by decide]
    simpa only [Nat.cast_one] using
      (pow_eq_of_modularPow (n := 6044564215380877) (a := 2) (bits := 53) (exponent := 6044564215380876) (residue := 1) (by decide) (by decide +kernel))
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl
    · change IsUnit (((2 : ℕ) : ZMod 6044564215380877)^((6044564215380877-1)/1643228707)-1)
      rw [show (6044564215380877-1 : ℕ)/1643228707 = 3678468 by decide]
      exact unit_of_coprime_residue
        (pow_eq_of_modularPow (n := 6044564215380877) (a := 2) (bits := 22) (exponent := 3678468) (residue := 2557830935426236) (by decide) (by decide +kernel)) (by decide) (by decide)

/-- Divisors whose residue two modulo three supplies an extra prime donor. -/
def extraResidueWitnesses : List (ℕ × ℕ) :=
  [(197, 1511699201), (199, 5573), (223, 345931211921), (227, 30249113), (233, 102019517),
    (239, 9337253), (241, 33594437), (263, 1860289672193285967149), (269, 5381),
    (271, 70992045629), (277, 23205953), (281, 620095337830078259309), (283, 3210353),
    (293, 9377), (307, 1229), (313, 5009), (331, 28573982813844735581), (337, 9437),
    (347, 254052581), (349, 30280637), (353, 566213), (359, 105686729),
    (367, 12032140801402278107479635835769), (373, 1493), (379, 804226375313), (401, 219749),
    (431, 66397745114241834349841), (433, 1733), (443, 50686289), (463, 174515813), (467, 9341),
    (487, 1949), (491, 648257847269), (499, 1997), (509, 4073), (523, 8369), (577, 2309),
    (619, 2477), (631, 55529), (643, 7186169), (653, 9784553), (661, 193013), (683, 120209),
    (701, 22433), (709, 2837), (733, 601061), (739, 5217341), (751, 13692233), (757, 2464793),
    (761, 14991701), (769, 141497), (809, 6473), (853, 2009669), (857, 6857), (883, 3533),
    (887, 124181), (929, 865829), (941, 7529), (967, 25706729), (971, 19421), (997, 3989),
    (1009, 16567781), (1013, 20261), (1021, 53093), (1033, 4133), (1039, 4157), (1049, 3784793),
    (1051, 92489), (1063, 4253), (1093, 4373), (1103, 114713), (1109, 4174277), (1129, 4517), (1187, 9497)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem extra_residue_certificate : ∀ row ∈ extraResidueWitnesses,
    row.2 % 3 = 2 ∧ ¬ 2 ∣ row.2 ∧ ¬ 5 ∣ row.2 ∧ ¬ 11 ∣ row.2 ∧
      row.2 ∣ 1 + 11 ^ (2 * row.1) := by
  decide +kernel

/-- Half-exponent divisors with short forced-prime chains. -/
def extraChainExclusions : Finset ℕ :=
  {211, 229, 251, 257, 311, 317, 383, 389, 397, 409, 439, 461, 479, 541, 547, 563, 601, 617, 659,
    691, 743, 773, 859, 907, 919, 937, 947, 991, 1019, 1087, 1091, 1117, 1123, 1151, 1153, 1163}

def extraExclusions : Finset ℕ :=
  extraChainExclusions ∪ (extraResidueWitnesses.toFinset.image Prod.fst)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem extra_exclusions_count : extraExclusions.card = 110 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem prime_between_191_and_419 : ∀ q : Fin 419, q.val.Prime → 191 ≤ q.val →
    q.val = 191 ∨ q.val = 193 ∨ q.val ∈ extraExclusions := by
  decide +kernel

#print axioms extra_residue_certificate
#print axioms prime_between_191_and_419

end Erdos1052ElevenResidueData
