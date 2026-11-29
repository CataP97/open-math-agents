import Erdos1052PocklingtonPow

namespace Erdos1052ExtraExponentClasses

open Erdos1052Pocklington

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_124123 : Nat.Prime 124123 := by
  refine prime_from_partial_factor_list (2 : ZMod 124123) [(151, 1), (137, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 124123) (a := 2) (bits := 17)
      (exponent := 124122) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 124123) (a := 2) (bits := 17)
        (exponent := 822) (residue := 89762)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 124123) (a := 2) (bits := 17)
        (exponent := 906) (residue := 26076)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_16384237 : Nat.Prime 16384237 := by
  refine prime_from_partial_factor_list (2 : ZMod 16384237) [(124123, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_124123
  · simpa using (pow_eq_of_modularPow (n := 16384237) (a := 2) (bits := 24)
      (exponent := 16384236) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 16384237) (a := 2) (bits := 24)
      (exponent := 132) (residue := 6655835)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_98305423 : Nat.Prime 98305423 := by
  refine prime_from_partial_factor_list (2 : ZMod 98305423) [(16384237, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_16384237
  · simpa using (pow_eq_of_modularPow (n := 98305423) (a := 2) (bits := 27)
      (exponent := 98305422) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 98305423) (a := 2) (bits := 27)
      (exponent := 6) (residue := 64)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_24656971 : Nat.Prime 24656971 := by
  refine prime_from_partial_factor_list (2 : ZMod 24656971) [(3719, 1), (17, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 24656971) (a := 2) (bits := 25)
      (exponent := 24656970) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 24656971) (a := 2) (bits := 25)
        (exponent := 6630) (residue := 2099792)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 24656971) (a := 2) (bits := 25)
        (exponent := 1450410) (residue := 3401616)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_1561512307516024940642967698779 : Nat.Prime 1561512307516024940642967698779 := by
  refine prime_from_partial_factor_list (2 : ZMod 1561512307516024940642967698779) [(98305423, 1), (24656971, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_98305423
    · exact prime_24656971
  · simpa using (pow_eq_of_modularPow (n := 1561512307516024940642967698779) (a := 2) (bits := 101)
      (exponent := 1561512307516024940642967698778) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 1561512307516024940642967698779) (a := 2) (bits := 101)
        (exponent := 15884294679409750778886) (residue := 260500292500196168094612965817)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 1561512307516024940642967698779) (a := 2) (bits := 101)
        (exponent := 63329445758606154042318) (residue := 730830792026865424354198641726)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_167553393621084508180871720014384259 : Nat.Prime 167553393621084508180871720014384259 := by
  refine prime_from_partial_factor_list (2 : ZMod 167553393621084508180871720014384259) [(1561512307516024940642967698779, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_1561512307516024940642967698779
  · simpa using (pow_eq_of_modularPow (n := 167553393621084508180871720014384259) (a := 2) (bits := 118)
      (exponent := 167553393621084508180871720014384258) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 167553393621084508180871720014384259) (a := 2) (bits := 118)
      (exponent := 107302) (residue := 14029442537869252047317686383472478)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_1453023029482044854944519555964740294049 : Nat.Prime 1453023029482044854944519555964740294049 := by
  refine prime_from_partial_factor_list (3 : ZMod 1453023029482044854944519555964740294049) [(167553393621084508180871720014384259, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_167553393621084508180871720014384259
  · simpa using (pow_eq_of_modularPow (n := 1453023029482044854944519555964740294049) (a := 3) (bits := 131)
      (exponent := 1453023029482044854944519555964740294048) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 1453023029482044854944519555964740294049) (a := 3) (bits := 131)
      (exponent := 8672) (residue := 304595914781450497117367231531761362125)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_363257 : Nat.Prime 363257 := by
  refine prime_from_partial_factor_list (2 : ZMod 363257) [(2671, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 363257) (a := 2) (bits := 19)
      (exponent := 363256) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 363257) (a := 2) (bits := 19)
      (exponent := 136) (residue := 324640)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_810861401403659 : Nat.Prime 810861401403659 := by
  refine prime_from_partial_factor_list (2 : ZMod 810861401403659) [(363257, 1), (4441, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_363257
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 810861401403659) (a := 2) (bits := 50)
      (exponent := 810861401403658) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 810861401403659) (a := 2) (bits := 50)
        (exponent := 2232197594) (residue := 566098549015185)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 810861401403659) (a := 2) (bits := 50)
        (exponent := 182585318938) (residue := 807004057353110)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_337837 : Nat.Prime 337837 := by
  refine prime_from_partial_factor_list (2 : ZMod 337837) [(599, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 337837) (a := 2) (bits := 19)
      (exponent := 337836) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 337837) (a := 2) (bits := 19)
      (exponent := 564) (residue := 322687)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_1393915463 : Nat.Prime 1393915463 := by
  refine prime_from_partial_factor_list (2 : ZMod 1393915463) [(337837, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_337837
  · simpa using (pow_eq_of_modularPow (n := 1393915463) (a := 2) (bits := 31)
      (exponent := 1393915462) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 1393915463) (a := 2) (bits := 31)
      (exponent := 4126) (residue := 109970619)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_1262887409479 : Nat.Prime 1262887409479 := by
  refine prime_from_partial_factor_list (2 : ZMod 1262887409479) [(1393915463, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_1393915463
  · simpa using (pow_eq_of_modularPow (n := 1262887409479) (a := 2) (bits := 41)
      (exponent := 1262887409478) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 1262887409479) (a := 2) (bits := 41)
      (exponent := 906) (residue := 148526688587)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_1292321638187455252994177180183 : Nat.Prime 1292321638187455252994177180183 := by
  refine prime_from_partial_factor_list (2 : ZMod 1292321638187455252994177180183) [(810861401403659, 1), (1262887409479, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_810861401403659
    · exact prime_1262887409479
  · simpa using (pow_eq_of_modularPow (n := 1292321638187455252994177180183) (a := 2) (bits := 101)
      (exponent := 1292321638187455252994177180182) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 1292321638187455252994177180183) (a := 2) (bits := 101)
        (exponent := 1593763910762498) (residue := 983544683497115384775387060249)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 1292321638187455252994177180183) (a := 2) (bits := 101)
        (exponent := 1023307088571417658) (residue := 436712533927820916851629600494)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_126311 : Nat.Prime 126311 := by
  refine prime_from_partial_factor_list (2 : ZMod 126311) [(743, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 126311) (a := 2) (bits := 17)
      (exponent := 126310) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 126311) (a := 2) (bits := 17)
      (exponent := 170) (residue := 46405)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_406072181461 : Nat.Prime 406072181461 := by
  refine prime_from_partial_factor_list (2 : ZMod 406072181461) [(126311, 1), (4871, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_126311
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 406072181461) (a := 2) (bits := 39)
      (exponent := 406072181460) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 406072181461) (a := 2) (bits := 39)
        (exponent := 3214860) (residue := 166251512051)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 406072181461) (a := 2) (bits := 39)
        (exponent := 83365260) (residue := 132137650264)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_42007034230754173811 : Nat.Prime 42007034230754173811 := by
  refine prime_from_partial_factor_list (2 : ZMod 42007034230754173811) [(406072181461, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_406072181461
  · simpa using (pow_eq_of_modularPow (n := 42007034230754173811) (a := 2) (bits := 66)
      (exponent := 42007034230754173810) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 42007034230754173811) (a := 2) (bits := 66)
      (exponent := 103447210) (residue := 8152609439335070732)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 : Nat.Prime 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 := by
  refine prime_from_partial_factor_list (3 : ZMod 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249) [(1292321638187455252994177180183, 1), (42007034230754173811, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_1292321638187455252994177180183
    · exact prime_42007034230754173811
  · simpa using (pow_eq_of_modularPow (n := 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249) (a := 3) (bits := 294)
      (exponent := 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368248) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249) (a := 3) (bits := 294)
        (exponent := 16795865667416042879191793883513464555483136139981251466056) (residue := 18358898578555690573762489665336075161956755465818676553601208863428819388947029385970865)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249) (a := 3) (bits := 294)
        (exponent := 516714903386357065397846306109206077646568603298905538103115525888168) (residue := 13838418335605030349826639104116142256376497643782461641346605847571768153769905307627352)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_858001 : Nat.Prime 858001 := by
  refine prime_from_partial_factor_list (3 : ZMod 858001) [(13, 1), (11, 1), (5, 3)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 858001) (a := 3) (bits := 20)
      (exponent := 858000) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 858001) (a := 3) (bits := 20)
        (exponent := 66000) (residue := 475197)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 858001) (a := 3) (bits := 20)
        (exponent := 78000) (residue := 157915)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 858001) (a := 3) (bits := 20)
        (exponent := 171600) (residue := 421970)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_121369 : Nat.Prime 121369 := by
  refine prime_from_partial_factor_list (3 : ZMod 121369) [(389, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 121369) (a := 3) (bits := 17)
      (exponent := 121368) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 121369) (a := 3) (bits := 17)
      (exponent := 312) (residue := 49099)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 : Nat.Prime 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 := by
  refine prime_from_partial_factor_list (3 : ZMod 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731) [(858001, 1), (121369, 1), (21841, 1), (8191, 1), (3121, 1), (2731, 1), (1613, 1), (1249, 1), (313, 1), (241, 1), (157, 1), (79, 1), (53, 1), (17, 1), (13, 2), (7, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_858001
    · exact prime_121369
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731) (a := 3) (bits := 312)
      (exponent := 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434730) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731) (a := 3) (bits := 312)
        (exponent := 6483053329048998784659966239141767082374662764927371788304544540589537622007920852094730) (residue := 4162616889054980497911072180538225943922020185688615180732039501929342782236992027624914089926)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731) (a := 3) (bits := 312)
        (exponent := 45831029664719739029216980391614623985074796916596906308341401184572369132318945521658170) (residue := 2750521005159665290992856317256465612170856944413875778445973564655914236543661633435376950807)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731) (a := 3) (bits := 312)
        (exponent := 254680016454254384242344017817401918339111900873149119625341674848695749701040158372699530) (residue := 2061081402947018226773302177667100252276735823242701939841440995744912754668843915855833184232)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731) (a := 3) (bits := 312)
        (exponent := 679094889436866073280067841917943510980898916734275414691379260208810141523674532904179030) (residue := 3899035931332223241377973127114142759820795302995691027554626183352825855319141491528496955739)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731) (a := 3) (bits := 312)
        (exponent := 1782270502844399233014109481944849502865922148981239962107365434274387654348099358865149130) (residue := 75266591608691014507250562095460372770745875666924692701906267507202100929380216687303640693)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731) (a := 3) (bits := 312)
        (exponent := 2036787345066777739376431963804421566621949112768381516564294222032355865697699779940728830) (residue := 3827206325503350432488731242733921419999072109463183037533876122341386026676329459992854916455)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731) (a := 3) (bits := 312)
        (exponent := 3448522157084544331207089704370660445408892143193087366235020161419940402492509670810992210) (residue := 3829865395296852746607327222085178373573482982203059496000786090676718101812455959710003213128)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731) (a := 3) (bits := 312)
        (exponent := 4453535820158022422927970931264912168490426762986749336859157342170027117069990471591777770) (residue := 1845552298126317810292400681467369914042330169303945028137919273804683344406146549003999820343)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731) (a := 3) (bits := 312)
        (exponent := 17771457633793514396923436719328675074902693376902395916092931374985188080576415651815113210) (residue := 5562466239377366300890180099031621744173022748957398617097578219872314606577729845797981956779)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731) (a := 3) (bits := 312)
        (exponent := 23080772777499460606792679224688279246657854883694812953265923321038854229130365556091827530) (residue := 1279924396664338404032060060199327603085571520002514803823795928478647876047954245594734454264)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731) (a := 3) (bits := 312)
        (exponent := 35429721269919554179853730529617040117481165776881846635268073378155183880384828656166435890) (residue := 1219642966649048513535874833681417519519840133822004282037836298692324572798212207163479110762)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731) (a := 3) (bits := 312)
        (exponent := 70410965055409746914392856875314877195500544645195568629583386333802074293929343025545954870) (residue := 1872980886443880373469034496563766781847920122304868464338539547857384393186842520535361785431)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731) (a := 3) (bits := 312)
        (exponent := 104952193195799434079944069682073118838576283527744338145982783403214412626800341490908121410) (residue := 474593195488303612621119180495199832674397334953135038475797958231996385256841177564220876653)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731) (a := 3) (bits := 312)
        (exponent := 327203896433962941543355040773522076379090766292379407161005148257080227601201064648125319690) (residue := 3096439689129434414472024688770613397540840292994976079506445782386357413398225080111491237705)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731) (a := 3) (bits := 312)
        (exponent := 427882018413643846633618130242298099880349463613111532441314424643874143786186007616779264210) (residue := 2830619534664192339211110340743146926868211922609801705816960728587100079587751570656405565417)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731) (a := 3) (bits := 312)
        (exponent := 794638034196767143748147956164267899777791860995778560248155360052909124174345442716875776390) (residue := 21613086401497213617550905392771423406553932114647604953970529875995369768836432931382880751)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_28046273581 : Nat.Prime 28046273581 := by
  refine prime_from_partial_factor_list (2 : ZMod 28046273581) [(39041, 1), (307, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 28046273581) (a := 2) (bits := 35)
      (exponent := 28046273580) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 28046273581) (a := 2) (bits := 35)
        (exponent := 718380) (residue := 18298241638)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 28046273581) (a := 2) (bits := 35)
        (exponent := 91355940) (residue := 8310140850)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_110491 : Nat.Prime 110491 := by
  refine prime_from_partial_factor_list (2 : ZMod 110491) [(127, 1), (29, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 110491) (a := 2) (bits := 17)
      (exponent := 110490) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 110491) (a := 2) (bits := 17)
        (exponent := 870) (residue := 64525)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 110491) (a := 2) (bits := 17)
        (exponent := 3810) (residue := 765)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_1643464247728189221623609 : Nat.Prime 1643464247728189221623609 := by
  refine prime_from_partial_factor_list (3 : ZMod 1643464247728189221623609) [(28046273581, 1), (110491, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_28046273581
    · exact prime_110491
  · simpa using (pow_eq_of_modularPow (n := 1643464247728189221623609) (a := 3) (bits := 81)
      (exponent := 1643464247728189221623608) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 1643464247728189221623609) (a := 3) (bits := 81)
        (exponent := 58598310502168) (residue := 1058537451063726728928090)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 1643464247728189221623609) (a := 3) (bits := 81)
        (exponent := 14874191090027144488) (residue := 178427696342233853775396)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_179299534877 : Nat.Prime 179299534877 := by
  refine prime_from_partial_factor_list (2 : ZMod 179299534877) [(397, 1), (379, 1), (73, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 179299534877) (a := 2) (bits := 38)
      (exponent := 179299534876) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 179299534877) (a := 2) (bits := 38)
        (exponent := 451636108) (residue := 31482535414)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 179299534877) (a := 2) (bits := 38)
        (exponent := 473085844) (residue := 102841375754)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 179299534877) (a := 2) (bits := 38)
        (exponent := 2456158012) (residue := 67327353113)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_155285743288572277679887 : Nat.Prime 155285743288572277679887 := by
  refine prime_from_partial_factor_list (3 : ZMod 155285743288572277679887) [(179299534877, 1), (1049, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_179299534877
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 155285743288572277679887) (a := 3) (bits := 78)
      (exponent := 155285743288572277679886) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 155285743288572277679887) (a := 3) (bits := 78)
        (exponent := 866068857318) (residue := 75624174303059915519845)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 155285743288572277679887) (a := 3) (bits := 78)
        (exponent := 148032167100640874814) (residue := 8613170171381506113852)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_1676281 : Nat.Prime 1676281 := by
  refine prime_from_partial_factor_list (2 : ZMod 1676281) [(229, 1), (61, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 1676281) (a := 2) (bits := 21)
      (exponent := 1676280) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 1676281) (a := 2) (bits := 21)
        (exponent := 7320) (residue := 1012635)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 1676281) (a := 2) (bits := 21)
        (exponent := 27480) (residue := 716487)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_70084436712553223 : Nat.Prime 70084436712553223 := by
  refine prime_from_partial_factor_list (3 : ZMod 70084436712553223) [(1676281, 1), (37987, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_1676281
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 70084436712553223) (a := 3) (bits := 56)
      (exponent := 70084436712553222) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 70084436712553223) (a := 3) (bits := 56)
        (exponent := 41809479862) (residue := 40465443404152146)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 70084436712553223) (a := 3) (bits := 56)
        (exponent := 1844958451906) (residue := 30164730194808484)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 : Nat.Prime 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 := by
  refine prime_from_partial_factor_list (3 : ZMod 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443) [(1643464247728189221623609, 1), (155285743288572277679887, 1), (70084436712553223, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact prime_1643464247728189221623609
    · exact prime_155285743288572277679887
    · exact prime_70084436712553223
  · simpa using (pow_eq_of_modularPow (n := 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443) (a := 3) (bits := 346)
      (exponent := 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606442) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443) (a := 3) (bits := 346)
        (exponent := 58146955411423477176677745056351683940160605230824674265581295625654125614687738) (residue := 90644390424026782508572102605746737920365397173865050727673068869172202853239169597832345405913593852987)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443) (a := 3) (bits := 346)
        (exponent := 615397397785146428799856951317872592976325069779811900630357740743364600116099766) (residue := 11124222449742639809934998286857438618528165982727648040777887173779098517885691337338456470816709195037)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443) (a := 3) (bits := 346)
        (exponent := 1363533001269066524213465815356508195351495719511673329015865732696018849832538515198854) (residue := 81701854746422896036361435926323115293765169178540222032524793411212605292652683360976375926328056800270)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_374399 : Nat.Prime 374399 := by
  refine prime_from_partial_factor_list (2 : ZMod 374399) [(1429, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 374399) (a := 2) (bits := 19)
      (exponent := 374398) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 374399) (a := 2) (bits := 19)
      (exponent := 262) (residue := 90934)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_1002640523 : Nat.Prime 1002640523 := by
  refine prime_from_partial_factor_list (2 : ZMod 1002640523) [(374399, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_374399
  · simpa using (pow_eq_of_modularPow (n := 1002640523) (a := 2) (bits := 30)
      (exponent := 1002640522) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 1002640523) (a := 2) (bits := 30)
      (exponent := 2678) (residue := 594304286)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_4195047948233 : Nat.Prime 4195047948233 := by
  refine prime_from_partial_factor_list (2 : ZMod 4195047948233) [(1002640523, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_1002640523
  · simpa using (pow_eq_of_modularPow (n := 4195047948233) (a := 2) (bits := 42)
      (exponent := 4195047948232) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 4195047948233) (a := 2) (bits := 42)
      (exponent := 4184) (residue := 1931890847893)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_5609122817914313723820539 : Nat.Prime 5609122817914313723820539 := by
  refine prime_from_partial_factor_list (3 : ZMod 5609122817914313723820539) [(4195047948233, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_4195047948233
  · simpa using (pow_eq_of_modularPow (n := 5609122817914313723820539) (a := 3) (bits := 83)
      (exponent := 5609122817914313723820538) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 5609122817914313723820539) (a := 3) (bits := 83)
      (exponent := 1337081932586) (residue := 1716320015176154010133416)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_215530409 : Nat.Prime 215530409 := by
  refine prime_from_partial_factor_list (2 : ZMod 215530409) [(58441, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 215530409) (a := 2) (bits := 28)
      (exponent := 215530408) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 215530409) (a := 2) (bits := 28)
      (exponent := 3688) (residue := 201841059)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_751727 : Nat.Prime 751727 := by
  refine prime_from_partial_factor_list (2 : ZMod 751727) [(8741, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 751727) (a := 2) (bits := 20)
      (exponent := 751726) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 751727) (a := 2) (bits := 20)
      (exponent := 86) (residue := 240776)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_168386849 : Nat.Prime 168386849 := by
  refine prime_from_partial_factor_list (2 : ZMod 168386849) [(751727, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_751727
  · simpa using (pow_eq_of_modularPow (n := 168386849) (a := 2) (bits := 28)
      (exponent := 168386848) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 168386849) (a := 2) (bits := 28)
      (exponent := 224) (residue := 165152885)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_93485380298571895397009 : Nat.Prime 93485380298571895397009 := by
  refine prime_from_partial_factor_list (2 : ZMod 93485380298571895397009) [(215530409, 1), (168386849, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_215530409
    · exact prime_168386849
  · simpa using (pow_eq_of_modularPow (n := 93485380298571895397009) (a := 2) (bits := 77)
      (exponent := 93485380298571895397008) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 93485380298571895397009) (a := 2) (bits := 77)
        (exponent := 433745663696912) (residue := 66006129158153164248991)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 93485380298571895397009) (a := 2) (bits := 77)
        (exponent := 555182194178192) (residue := 88604693029301135798011)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_1807447391779 : Nat.Prime 1807447391779 := by
  refine prime_from_partial_factor_list (3 : ZMod 1807447391779) [(4493, 1), (431, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 1807447391779) (a := 3) (bits := 41)
      (exponent := 1807447391778) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 1807447391779) (a := 3) (bits := 41)
        (exponent := 402280746) (residue := 745853444959)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 1807447391779) (a := 3) (bits := 41)
        (exponent := 4193613438) (residue := 1172788798236)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_7618003 : Nat.Prime 7618003 := by
  refine prime_from_partial_factor_list (2 : ZMod 7618003) [(5851, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 7618003) (a := 2) (bits := 23)
      (exponent := 7618002) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 7618003) (a := 2) (bits := 23)
      (exponent := 1302) (residue := 7553741)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_110459 : Nat.Prime 110459 := by
  refine prime_from_partial_factor_list (2 : ZMod 110459) [(55229, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 110459) (a := 2) (bits := 17)
      (exponent := 110458) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 110459) (a := 2) (bits := 17)
      (exponent := 2) (residue := 4)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_489333371 : Nat.Prime 489333371 := by
  refine prime_from_partial_factor_list (3 : ZMod 489333371) [(110459, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_110459
  · simpa using (pow_eq_of_modularPow (n := 489333371) (a := 3) (bits := 29)
      (exponent := 489333370) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 489333371) (a := 3) (bits := 29)
      (exponent := 4430) (residue := 177951636)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_99759313 : Nat.Prime 99759313 := by
  refine prime_from_partial_factor_list (2 : ZMod 99759313) [(16111, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 99759313) (a := 2) (bits := 27)
      (exponent := 99759312) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 99759313) (a := 2) (bits := 27)
      (exponent := 6192) (residue := 29002632)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_53870029021 : Nat.Prime 53870029021 := by
  refine prime_from_partial_factor_list (2 : ZMod 53870029021) [(99759313, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_99759313
  · simpa using (pow_eq_of_modularPow (n := 53870029021) (a := 2) (bits := 36)
      (exponent := 53870029020) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 53870029021) (a := 2) (bits := 36)
      (exponent := 540) (residue := 6445197131)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_6224050496636423881 : Nat.Prime 6224050496636423881 := by
  refine prime_from_partial_factor_list (2 : ZMod 6224050496636423881) [(53870029021, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_53870029021
  · simpa using (pow_eq_of_modularPow (n := 6224050496636423881) (a := 2) (bits := 63)
      (exponent := 6224050496636423880) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 6224050496636423881) (a := 2) (bits := 63)
      (exponent := 115538280) (residue := 5777778621035872883)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_86937537337017568769809 : Nat.Prime 86937537337017568769809 := by
  refine prime_from_partial_factor_list (2 : ZMod 86937537337017568769809) [(6224050496636423881, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_6224050496636423881
  · simpa using (pow_eq_of_modularPow (n := 86937537337017568769809) (a := 2) (bits := 77)
      (exponent := 86937537337017568769808) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 86937537337017568769809) (a := 2) (bits := 77)
      (exponent := 13968) (residue := 35601415772317556010506)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_8159927869564849092796028544559 : Nat.Prime 8159927869564849092796028544559 := by
  refine prime_from_partial_factor_list (2 : ZMod 8159927869564849092796028544559) [(86937537337017568769809, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_86937537337017568769809
  · simpa using (pow_eq_of_modularPow (n := 8159927869564849092796028544559) (a := 2) (bits := 103)
      (exponent := 8159927869564849092796028544558) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 8159927869564849092796028544559) (a := 2) (bits := 103)
      (exponent := 93859662) (residue := 5905849570380351456382822373432)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_6885357560205319573060633896800918448254904729193 : Nat.Prime 6885357560205319573060633896800918448254904729193 := by
  refine prime_from_partial_factor_list (3 : ZMod 6885357560205319573060633896800918448254904729193) [(8159927869564849092796028544559, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_8159927869564849092796028544559
  · simpa using (pow_eq_of_modularPow (n := 6885357560205319573060633896800918448254904729193) (a := 3) (bits := 163)
      (exponent := 6885357560205319573060633896800918448254904729192) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 6885357560205319573060633896800918448254904729193) (a := 3) (bits := 163)
      (exponent := 843801277445912088) (residue := 5644532893617255775340328580532751022363707821996)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_443418473521 : Nat.Prime 443418473521 := by
  refine prime_from_partial_factor_list (3 : ZMod 443418473521) [(2621, 1), (521, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 443418473521) (a := 3) (bits := 39)
      (exponent := 443418473520) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 443418473521) (a := 3) (bits := 39)
        (exponent := 169179120) (residue := 404194451498)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 443418473521) (a := 3) (bits := 39)
        (exponent := 851091120) (residue := 287144826296)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_300012499 : Nat.Prime 300012499 := by
  refine prime_from_partial_factor_list (2 : ZMod 300012499) [(2657, 1), (41, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 300012499) (a := 2) (bits := 29)
      (exponent := 300012498) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 300012499) (a := 2) (bits := 29)
        (exponent := 112914) (residue := 28838373)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 300012499) (a := 2) (bits := 29)
        (exponent := 7317378) (residue := 70804620)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_635021 : Nat.Prime 635021 := by
  refine prime_from_partial_factor_list (2 : ZMod 635021) [(31751, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 635021) (a := 2) (bits := 20)
      (exponent := 635020) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 635021) (a := 2) (bits := 20)
      (exponent := 20) (residue := 413555)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_58421933 : Nat.Prime 58421933 := by
  refine prime_from_partial_factor_list (2 : ZMod 58421933) [(635021, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_635021
  · simpa using (pow_eq_of_modularPow (n := 58421933) (a := 2) (bits := 26)
      (exponent := 58421932) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 58421933) (a := 2) (bits := 26)
      (exponent := 92) (residue := 48825123)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_1533926272849 : Nat.Prime 1533926272849 := by
  refine prime_from_partial_factor_list (3 : ZMod 1533926272849) [(58421933, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_58421933
  · simpa using (pow_eq_of_modularPow (n := 1533926272849) (a := 3) (bits := 41)
      (exponent := 1533926272848) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 1533926272849) (a := 3) (bits := 41)
      (exponent := 26256) (residue := 351451825201)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_16025741 : Nat.Prime 16025741 := by
  refine prime_from_partial_factor_list (2 : ZMod 16025741) [(233, 1), (181, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 16025741) (a := 2) (bits := 24)
      (exponent := 16025740) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 16025741) (a := 2) (bits := 24)
        (exponent := 68780) (residue := 6162833)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 16025741) (a := 2) (bits := 24)
        (exponent := 88540) (residue := 8569329)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_73205584889 : Nat.Prime 73205584889 := by
  refine prime_from_partial_factor_list (3 : ZMod 73205584889) [(16025741, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_16025741
  · simpa using (pow_eq_of_modularPow (n := 73205584889) (a := 3) (bits := 37)
      (exponent := 73205584888) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 73205584889) (a := 3) (bits := 37)
      (exponent := 4568) (residue := 70954170616)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_8573519 : Nat.Prime 8573519 := by
  refine prime_from_partial_factor_list (2 : ZMod 8573519) [(5171, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 8573519) (a := 2) (bits := 24)
      (exponent := 8573518) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 8573519) (a := 2) (bits := 24)
      (exponent := 1658) (residue := 6960411)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_1117889 : Nat.Prime 1117889 := by
  refine prime_from_partial_factor_list (2 : ZMod 1117889) [(17467, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 1117889) (a := 2) (bits := 21)
      (exponent := 1117888) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 1117889) (a := 2) (bits := 21)
      (exponent := 64) (residue := 358089)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_86124003836379527 : Nat.Prime 86124003836379527 := by
  refine prime_from_partial_factor_list (2 : ZMod 86124003836379527) [(8573519, 1), (1117889, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_8573519
    · exact prime_1117889
  · simpa using (pow_eq_of_modularPow (n := 86124003836379527) (a := 2) (bits := 57)
      (exponent := 86124003836379526) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 86124003836379527) (a := 2) (bits := 57)
        (exponent := 10045350554) (residue := 69860374212008935)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 86124003836379527) (a := 2) (bits := 57)
        (exponent := 77041641734) (residue := 52080769539559681)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_6975729612775483517844546731 : Nat.Prime 6975729612775483517844546731 := by
  refine prime_from_partial_factor_list (3 : ZMod 6975729612775483517844546731) [(86124003836379527, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_86124003836379527
  · simpa using (pow_eq_of_modularPow (n := 6975729612775483517844546731) (a := 3) (bits := 93)
      (exponent := 6975729612775483517844546730) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 6975729612775483517844546731) (a := 3) (bits := 93)
      (exponent := 80996345990) (residue := 3507625632960622547798297944)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_366994123 : Nat.Prime 366994123 := by
  refine prime_from_partial_factor_list (3 : ZMod 366994123) [(9283, 1), (599, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 366994123) (a := 3) (bits := 29)
      (exponent := 366994122) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 366994123) (a := 3) (bits := 29)
        (exponent := 39534) (residue := 304858254)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 366994123) (a := 3) (bits := 29)
        (exponent := 612678) (residue := 201979991)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_269623 : Nat.Prime 269623 := by
  refine prime_from_partial_factor_list (2 : ZMod 269623) [(4993, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 269623) (a := 2) (bits := 19)
      (exponent := 269622) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 269623) (a := 2) (bits := 19)
      (exponent := 54) (residue := 221478)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_2655094158137 : Nat.Prime 2655094158137 := by
  refine prime_from_partial_factor_list (2 : ZMod 2655094158137) [(269623, 1), (25121, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_269623
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 2655094158137) (a := 2) (bits := 42)
      (exponent := 2655094158136) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 2655094158137) (a := 2) (bits := 42)
        (exponent := 9847432) (residue := 2064193869671)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 2655094158137) (a := 2) (bits := 42)
        (exponent := 105692216) (residue := 1461441513150)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_21240753265097 : Nat.Prime 21240753265097 := by
  refine prime_from_partial_factor_list (2 : ZMod 21240753265097) [(2655094158137, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_2655094158137
  · simpa using (pow_eq_of_modularPow (n := 21240753265097) (a := 2) (bits := 45)
      (exponent := 21240753265096) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 21240753265097) (a := 2) (bits := 45)
      (exponent := 8) (residue := 256)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_9293424294571360217 : Nat.Prime 9293424294571360217 := by
  refine prime_from_partial_factor_list (3 : ZMod 9293424294571360217) [(21240753265097, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_21240753265097
  · simpa using (pow_eq_of_modularPow (n := 9293424294571360217) (a := 3) (bits := 64)
      (exponent := 9293424294571360216) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 9293424294571360217) (a := 3) (bits := 64)
      (exponent := 437528) (residue := 3517700697625967342)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_1081756861144651 : Nat.Prime 1081756861144651 := by
  refine prime_from_partial_factor_list (3 : ZMod 1081756861144651) [(12809, 1), (5507, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 1081756861144651) (a := 3) (bits := 50)
      (exponent := 1081756861144650) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 1081756861144651) (a := 3) (bits := 50)
        (exponent := 84452873850) (residue := 1026264327731685)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 1081756861144651) (a := 3) (bits := 50)
        (exponent := 196433059950) (residue := 1079856705107535)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_12550478467 : Nat.Prime 12550478467 := by
  refine prime_from_partial_factor_list (3 : ZMod 12550478467) [(54293, 1), (653, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 12550478467) (a := 3) (bits := 34)
      (exponent := 12550478466) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 12550478467) (a := 3) (bits := 34)
        (exponent := 231162) (residue := 215274054)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 12550478467) (a := 3) (bits := 34)
        (exponent := 19219722) (residue := 8685690442)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_1330725593 : Nat.Prime 1330725593 := by
  refine prime_from_partial_factor_list (3 : ZMod 1330725593) [(673, 1), (67, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 1330725593) (a := 3) (bits := 31)
      (exponent := 1330725592) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 1330725593) (a := 3) (bits := 31)
        (exponent := 1977304) (residue := 1213316430)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 1330725593) (a := 3) (bits := 31)
        (exponent := 19861576) (residue := 189457217)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_283979 : Nat.Prime 283979 := by
  refine prime_from_partial_factor_list (2 : ZMod 283979) [(1327, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 283979) (a := 2) (bits := 19)
      (exponent := 283978) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 283979) (a := 2) (bits := 19)
      (exponent := 214) (residue := 41404)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_4668478921 : Nat.Prime 4668478921 := by
  refine prime_from_partial_factor_list (3 : ZMod 4668478921) [(691, 1), (383, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 4668478921) (a := 3) (bits := 33)
      (exponent := 4668478920) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 4668478921) (a := 3) (bits := 33)
        (exponent := 6756120) (residue := 1894571476)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 4668478921) (a := 3) (bits := 33)
        (exponent := 12189240) (residue := 4373419270)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_5045586197318561 : Nat.Prime 5045586197318561 := by
  refine prime_from_partial_factor_list (3 : ZMod 5045586197318561) [(8629, 1), (5683, 1), (907, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 5045586197318561) (a := 3) (bits := 53)
      (exponent := 5045586197318560) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 5045586197318561) (a := 3) (bits := 53)
        (exponent := 584724324640) (residue := 3119735886840291)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 5045586197318561) (a := 3) (bits := 53)
        (exponent := 887838500320) (residue := 4288006615212641)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 5045586197318561) (a := 3) (bits := 53)
        (exponent := 5562939578080) (residue := 4038868965445578)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_3138112889 : Nat.Prime 3138112889 := by
  refine prime_from_partial_factor_list (3 : ZMod 3138112889) [(17599, 1), (719, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 3138112889) (a := 3) (bits := 32)
      (exponent := 3138112888) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 3138112889) (a := 3) (bits := 32)
        (exponent := 178312) (residue := 1377129573)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 3138112889) (a := 3) (bits := 32)
        (exponent := 4364552) (residue := 145783057)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_275969 : Nat.Prime 275969 := by
  refine prime_from_partial_factor_list (2 : ZMod 275969) [(11, 1), (7, 2)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 275969) (a := 2) (bits := 19)
      (exponent := 275968) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 275969) (a := 2) (bits := 19)
        (exponent := 25088) (residue := 201744)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 275969) (a := 2) (bits := 19)
        (exponent := 39424) (residue := 52789)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_417817067 : Nat.Prime 417817067 := by
  refine prime_from_partial_factor_list (3 : ZMod 417817067) [(275969, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_275969
  · simpa using (pow_eq_of_modularPow (n := 417817067) (a := 3) (bits := 29)
      (exponent := 417817066) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 417817067) (a := 3) (bits := 29)
      (exponent := 1514) (residue := 382396445)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_191021 : Nat.Prime 191021 := by
  refine prime_from_partial_factor_list (2 : ZMod 191021) [(9551, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 191021) (a := 2) (bits := 18)
      (exponent := 191020) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 191021) (a := 2) (bits := 18)
      (exponent := 20) (residue := 93471)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_1485778288798957523 : Nat.Prime 1485778288798957523 := by
  refine prime_from_partial_factor_list (3 : ZMod 1485778288798957523) [(191021, 1), (92831, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_191021
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 1485778288798957523) (a := 3) (bits := 61)
      (exponent := 1485778288798957522) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 1485778288798957523) (a := 3) (bits := 61)
        (exponent := 7778088737882) (residue := 1036951591989616905)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 1485778288798957523) (a := 3) (bits := 61)
        (exponent := 16005195342062) (residue := 679379953376173459)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_402133 : Nat.Prime 402133 := by
  refine prime_from_partial_factor_list (2 : ZMod 402133) [(47, 1), (31, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 402133) (a := 2) (bits := 19)
      (exponent := 402132) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 402133) (a := 2) (bits := 19)
        (exponent := 8556) (residue := 401184)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 402133) (a := 2) (bits := 19)
        (exponent := 12972) (residue := 375986)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_7102927740195899 : Nat.Prime 7102927740195899 := by
  refine prime_from_partial_factor_list (3 : ZMod 7102927740195899) [(402133, 1), (20431, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_402133
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 7102927740195899) (a := 3) (bits := 53)
      (exponent := 7102927740195898) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 7102927740195899) (a := 3) (bits := 53)
        (exponent := 17663130706) (residue := 3238644448832910)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 7102927740195899) (a := 3) (bits := 53)
        (exponent := 347654433958) (residue := 5986412271624973)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_131147801 : Nat.Prime 131147801 := by
  refine prime_from_partial_factor_list (3 : ZMod 131147801) [(829, 1), (113, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 131147801) (a := 3) (bits := 27)
      (exponent := 131147800) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 131147801) (a := 3) (bits := 27)
        (exponent := 158200) (residue := 128780962)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 131147801) (a := 3) (bits := 27)
        (exponent := 1160600) (residue := 16405508)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_48037657 : Nat.Prime 48037657 := by
  refine prime_from_partial_factor_list (2 : ZMod 48037657) [(17713, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 48037657) (a := 2) (bits := 26)
      (exponent := 48037656) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 48037657) (a := 2) (bits := 26)
      (exponent := 2712) (residue := 10940736)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_397237 : Nat.Prime 397237 := by
  refine prime_from_partial_factor_list (2 : ZMod 397237) [(4729, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 397237) (a := 2) (bits := 19)
      (exponent := 397236) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 397237) (a := 2) (bits := 19)
      (exponent := 84) (residue := 171814)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_1588949 : Nat.Prime 1588949 := by
  refine prime_from_partial_factor_list (2 : ZMod 1588949) [(397237, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_397237
  · simpa using (pow_eq_of_modularPow (n := 1588949) (a := 2) (bits := 21)
      (exponent := 1588948) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 1588949) (a := 2) (bits := 21)
      (exponent := 4) (residue := 16)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_29768460950472271 : Nat.Prime 29768460950472271 := by
  refine prime_from_partial_factor_list (2 : ZMod 29768460950472271) [(48037657, 1), (1588949, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_48037657
    · exact prime_1588949
  · simpa using (pow_eq_of_modularPow (n := 29768460950472271) (a := 2) (bits := 55)
      (exponent := 29768460950472270) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 29768460950472271) (a := 2) (bits := 55)
        (exponent := 619690110) (residue := 18730063666571446)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 29768460950472271) (a := 2) (bits := 55)
        (exponent := 18734686230) (residue := 4478935617496115)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_30140194213 : Nat.Prime 30140194213 := by
  refine prime_from_partial_factor_list (2 : ZMod 30140194213) [(3169, 1), (757, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 30140194213) (a := 2) (bits := 35)
      (exponent := 30140194212) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 30140194213) (a := 2) (bits := 35)
        (exponent := 9510948) (residue := 16075124282)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 30140194213) (a := 2) (bits := 35)
        (exponent := 39815316) (residue := 11028311079)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_252182368360125289180898199073630970779 : Nat.Prime 252182368360125289180898199073630970779 := by
  refine prime_from_partial_factor_list (3 : ZMod 252182368360125289180898199073630970779) [(29768460950472271, 1), (30140194213, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_29768460950472271
    · exact prime_30140194213
  · simpa using (pow_eq_of_modularPow (n := 252182368360125289180898199073630970779) (a := 3) (bits := 128)
      (exponent := 252182368360125289180898199073630970778) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 252182368360125289180898199073630970779) (a := 3) (bits := 128)
        (exponent := 8471461416151057806918) (residue := 223687602764309330197127209742805499078)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 252182368360125289180898199073630970779) (a := 3) (bits := 128)
        (exponent := 8366978878037705668346623506) (residue := 68754406920079089848437816384230936613)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_535070645969 : Nat.Prime 535070645969 := by
  refine prime_from_partial_factor_list (3 : ZMod 535070645969) [(863, 1), (647, 1), (593, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 535070645969) (a := 3) (bits := 39)
      (exponent := 535070645968) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 535070645969) (a := 3) (bits := 39)
        (exponent := 620012336) (residue := 97380363322)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 535070645969) (a := 3) (bits := 39)
        (exponent := 827002544) (residue := 179436666890)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 535070645969) (a := 3) (bits := 39)
        (exponent := 902311376) (residue := 26047920814)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_35534561977 : Nat.Prime 35534561977 := by
  refine prime_from_partial_factor_list (3 : ZMod 35534561977) [(9221, 1), (313, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 35534561977) (a := 3) (bits := 36)
      (exponent := 35534561976) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 35534561977) (a := 3) (bits := 36)
        (exponent := 3853656) (residue := 8982414424)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 35534561977) (a := 3) (bits := 36)
        (exponent := 113528952) (residue := 25378797242)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_7496743 : Nat.Prime 7496743 := by
  refine prime_from_partial_factor_list (2 : ZMod 7496743) [(1171, 1), (97, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 7496743) (a := 2) (bits := 23)
      (exponent := 7496742) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 7496743) (a := 2) (bits := 23)
        (exponent := 6402) (residue := 906852)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 7496743) (a := 2) (bits := 23)
        (exponent := 77286) (residue := 4073421)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_224902291 : Nat.Prime 224902291 := by
  refine prime_from_partial_factor_list (2 : ZMod 224902291) [(7496743, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_7496743
  · simpa using (pow_eq_of_modularPow (n := 224902291) (a := 2) (bits := 28)
      (exponent := 224902290) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 224902291) (a := 2) (bits := 28)
      (exponent := 30) (residue := 174132660)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_425796183929 : Nat.Prime 425796183929 := by
  refine prime_from_partial_factor_list (3 : ZMod 425796183929) [(1567, 1), (1229, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 425796183929) (a := 3) (bits := 39)
      (exponent := 425796183928) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 425796183929) (a := 3) (bits := 39)
        (exponent := 271726984) (residue := 384529071375)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 425796183929) (a := 3) (bits := 39)
        (exponent := 346457432) (residue := 161559987)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_880060241 : Nat.Prime 880060241 := by
  refine prime_from_partial_factor_list (3 : ZMod 880060241) [(983, 1), (31, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 880060241) (a := 3) (bits := 30)
      (exponent := 880060240) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 880060241) (a := 3) (bits := 30)
        (exponent := 895280) (residue := 421390786)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 880060241) (a := 3) (bits := 30)
        (exponent := 28389040) (residue := 231910936)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_11429309 : Nat.Prime 11429309 := by
  refine prime_from_partial_factor_list (2 : ZMod 11429309) [(617, 1), (421, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 11429309) (a := 2) (bits := 24)
      (exponent := 11429308) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 11429309) (a := 2) (bits := 24)
        (exponent := 18524) (residue := 10591190)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 11429309) (a := 2) (bits := 24)
        (exponent := 27148) (residue := 946868)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_24651922299337 : Nat.Prime 24651922299337 := by
  refine prime_from_partial_factor_list (3 : ZMod 24651922299337) [(11429309, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_11429309
  · simpa using (pow_eq_of_modularPow (n := 24651922299337) (a := 3) (bits := 45)
      (exponent := 24651922299336) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 24651922299337) (a := 3) (bits := 45)
      (exponent := 2156904) (residue := 742646415307)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_586153 : Nat.Prime 586153 := by
  refine prime_from_partial_factor_list (2 : ZMod 586153) [(1163, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 586153) (a := 2) (bits := 20)
      (exponent := 586152) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 586153) (a := 2) (bits := 20)
      (exponent := 504) (residue := 532029)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_26015176530521 : Nat.Prime 26015176530521 := by
  refine prime_from_partial_factor_list (3 : ZMod 26015176530521) [(8821, 1), (1051, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 26015176530521) (a := 3) (bits := 45)
      (exponent := 26015176530520) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 26015176530521) (a := 3) (bits := 45)
        (exponent := 2949232120) (residue := 16306066411442)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 26015176530521) (a := 3) (bits := 45)
        (exponent := 24752784520) (residue := 8587395942654)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_226073453 : Nat.Prime 226073453 := by
  refine prime_from_partial_factor_list (2 : ZMod 226073453) [(1549, 1), (107, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 226073453) (a := 2) (bits := 28)
      (exponent := 226073452) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 226073453) (a := 2) (bits := 28)
        (exponent := 145948) (residue := 114389143)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 226073453) (a := 2) (bits := 28)
        (exponent := 2112836) (residue := 5651117)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_3139909 : Nat.Prime 3139909 := by
  refine prime_from_partial_factor_list (2 : ZMod 3139909) [(1123, 1), (233, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 3139909) (a := 2) (bits := 22)
      (exponent := 3139908) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 3139909) (a := 2) (bits := 22)
        (exponent := 2796) (residue := 1408829)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 3139909) (a := 2) (bits := 22)
        (exponent := 13476) (residue := 2487516)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_37678909 : Nat.Prime 37678909 := by
  refine prime_from_partial_factor_list (2 : ZMod 37678909) [(3139909, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_3139909
  · simpa using (pow_eq_of_modularPow (n := 37678909) (a := 2) (bits := 26)
      (exponent := 37678908) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 37678909) (a := 2) (bits := 26)
      (exponent := 12) (residue := 4096)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_3767891 : Nat.Prime 3767891 := by
  refine prime_from_partial_factor_list (2 : ZMod 3767891) [(2833, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 3767891) (a := 2) (bits := 22)
      (exponent := 3767890) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 3767891) (a := 2) (bits := 22)
      (exponent := 1330) (residue := 3091725)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_313991 : Nat.Prime 313991 := by
  refine prime_from_partial_factor_list (2 : ZMod 313991) [(1847, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 313991) (a := 2) (bits := 19)
      (exponent := 313990) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 313991) (a := 2) (bits := 19)
      (exponent := 170) (residue := 59219)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_1551619 : Nat.Prime 1551619 := by
  refine prime_from_partial_factor_list (2 : ZMod 1551619) [(86201, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 1551619) (a := 2) (bits := 21)
      (exponent := 1551618) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 1551619) (a := 2) (bits := 21)
      (exponent := 18) (residue := 262144)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_3286329043 : Nat.Prime 3286329043 := by
  refine prime_from_partial_factor_list (3 : ZMod 3286329043) [(1551619, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_1551619
  · simpa using (pow_eq_of_modularPow (n := 3286329043) (a := 3) (bits := 32)
      (exponent := 3286329042) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 3286329043) (a := 3) (bits := 32)
      (exponent := 2118) (residue := 337325192)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_1797773 : Nat.Prime 1797773 := by
  refine prime_from_partial_factor_list (2 : ZMod 1797773) [(19541, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 1797773) (a := 2) (bits := 21)
      (exponent := 1797772) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 1797773) (a := 2) (bits := 21)
      (exponent := 92) (residue := 1407420)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_12144217 : Nat.Prime 12144217 := by
  refine prime_from_partial_factor_list (2 : ZMod 12144217) [(72287, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 12144217) (a := 2) (bits := 24)
      (exponent := 12144216) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 12144217) (a := 2) (bits := 24)
      (exponent := 168) (residue := 5949373)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_437191813 : Nat.Prime 437191813 := by
  refine prime_from_partial_factor_list (2 : ZMod 437191813) [(12144217, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_12144217
  · simpa using (pow_eq_of_modularPow (n := 437191813) (a := 2) (bits := 29)
      (exponent := 437191812) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 437191813) (a := 2) (bits := 29)
      (exponent := 36) (residue := 80362095)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_117598477011619 : Nat.Prime 117598477011619 := by
  refine prime_from_partial_factor_list (3 : ZMod 117598477011619) [(437191813, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_437191813
  · simpa using (pow_eq_of_modularPow (n := 117598477011619) (a := 3) (bits := 47)
      (exponent := 117598477011618) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 117598477011619) (a := 3) (bits := 47)
      (exponent := 268986) (residue := 38155957735967)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_224569 : Nat.Prime 224569 := by
  refine prime_from_partial_factor_list (2 : ZMod 224569) [(3119, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 224569) (a := 2) (bits := 18)
      (exponent := 224568) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 224569) (a := 2) (bits := 18)
      (exponent := 72) (residue := 89079)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_2694829 : Nat.Prime 2694829 := by
  refine prime_from_partial_factor_list (2 : ZMod 2694829) [(224569, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_224569
  · simpa using (pow_eq_of_modularPow (n := 2694829) (a := 2) (bits := 22)
      (exponent := 2694828) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 2694829) (a := 2) (bits := 22)
      (exponent := 12) (residue := 4096)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_114584129081 : Nat.Prime 114584129081 := by
  refine prime_from_partial_factor_list (3 : ZMod 114584129081) [(2694829, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_2694829
  · simpa using (pow_eq_of_modularPow (n := 114584129081) (a := 3) (bits := 37)
      (exponent := 114584129080) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 114584129081) (a := 3) (bits := 37)
      (exponent := 42520) (residue := 17439027620)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_2178571 : Nat.Prime 2178571 := by
  refine prime_from_partial_factor_list (2 : ZMod 2178571) [(719, 1), (101, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 2178571) (a := 2) (bits := 22)
      (exponent := 2178570) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 2178571) (a := 2) (bits := 22)
        (exponent := 3030) (residue := 853722)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 2178571) (a := 2) (bits := 22)
        (exponent := 21570) (residue := 698612)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_13071427 : Nat.Prime 13071427 := by
  refine prime_from_partial_factor_list (2 : ZMod 13071427) [(2178571, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_2178571
  · simpa using (pow_eq_of_modularPow (n := 13071427) (a := 2) (bits := 24)
      (exponent := 13071426) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 13071427) (a := 2) (bits := 24)
      (exponent := 6) (residue := 64)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_7681945177 : Nat.Prime 7681945177 := by
  refine prime_from_partial_factor_list (3 : ZMod 7681945177) [(1069, 1), (103, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 7681945177) (a := 3) (bits := 33)
      (exponent := 7681945176) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 7681945177) (a := 3) (bits := 33)
        (exponent := 7186104) (residue := 6217863814)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 7681945177) (a := 3) (bits := 33)
        (exponent := 74581992) (residue := 4621064819)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_521881 : Nat.Prime 521881 := by
  refine prime_from_partial_factor_list (2 : ZMod 521881) [(4349, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 521881) (a := 2) (bits := 19)
      (exponent := 521880) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 521881) (a := 2) (bits := 19)
      (exponent := 120) (residue := 152289)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_121398914459 : Nat.Prime 121398914459 := by
  refine prime_from_partial_factor_list (3 : ZMod 121398914459) [(521881, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_521881
  · simpa using (pow_eq_of_modularPow (n := 121398914459) (a := 3) (bits := 37)
      (exponent := 121398914458) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 121398914459) (a := 3) (bits := 37)
      (exponent := 232618) (residue := 113883307510)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_314468041 : Nat.Prime 314468041 := by
  refine prime_from_partial_factor_list (3 : ZMod 314468041) [(1109, 1), (139, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 314468041) (a := 3) (bits := 29)
      (exponent := 314468040) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 314468041) (a := 3) (bits := 29)
        (exponent := 283560) (residue := 102439217)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 314468041) (a := 3) (bits := 29)
        (exponent := 2262360) (residue := 60641098)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_415963 : Nat.Prime 415963 := by
  refine prime_from_partial_factor_list (2 : ZMod 415963) [(7703, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 415963) (a := 2) (bits := 19)
      (exponent := 415962) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 415963) (a := 2) (bits := 19)
      (exponent := 54) (residue := 64893)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_22462003 : Nat.Prime 22462003 := by
  refine prime_from_partial_factor_list (2 : ZMod 22462003) [(415963, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_415963
  · simpa using (pow_eq_of_modularPow (n := 22462003) (a := 2) (bits := 25)
      (exponent := 22462002) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 22462003) (a := 2) (bits := 25)
      (exponent := 54) (residue := 2127066)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_5297035427 : Nat.Prime 5297035427 := by
  refine prime_from_partial_factor_list (3 : ZMod 5297035427) [(1973, 1), (1129, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 5297035427) (a := 3) (bits := 33)
      (exponent := 5297035426) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 5297035427) (a := 3) (bits := 33)
        (exponent := 2684762) (residue := 341840008)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 5297035427) (a := 3) (bits := 33)
        (exponent := 4691794) (residue := 36664756)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_59301371 : Nat.Prime 59301371 := by
  refine prime_from_partial_factor_list (3 : ZMod 59301371) [(5099, 1), (1163, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 59301371) (a := 3) (bits := 26)
      (exponent := 59301370) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 59301371) (a := 3) (bits := 26)
        (exponent := 11630) (residue := 33967897)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 59301371) (a := 3) (bits := 26)
        (exponent := 50990) (residue := 55207397)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_2983620281 : Nat.Prime 2983620281 := by
  refine prime_from_partial_factor_list (3 : ZMod 2983620281) [(1201, 1), (359, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 2983620281) (a := 3) (bits := 32)
      (exponent := 2983620280) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 2983620281) (a := 3) (bits := 32)
        (exponent := 2484280) (residue := 1749866969)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 2983620281) (a := 3) (bits := 32)
        (exponent := 8310920) (residue := 1155160728)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_130651 : Nat.Prime 130651 := by
  refine prime_from_partial_factor_list (2 : ZMod 130651) [(67, 1), (13, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 130651) (a := 2) (bits := 17)
      (exponent := 130650) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 130651) (a := 2) (bits := 17)
        (exponent := 1950) (residue := 11801)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 130651) (a := 2) (bits := 17)
        (exponent := 10050) (residue := 6827)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_474850798199 : Nat.Prime 474850798199 := by
  refine prime_from_partial_factor_list (2 : ZMod 474850798199) [(130651, 1), (15271, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_130651
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 474850798199) (a := 2) (bits := 39)
      (exponent := 474850798198) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 474850798199) (a := 2) (bits := 39)
        (exponent := 3634498) (residue := 222029894352)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 474850798199) (a := 2) (bits := 39)
        (exponent := 31094938) (residue := 203000248163)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_1494146082170996729339 : Nat.Prime 1494146082170996729339 := by
  refine prime_from_partial_factor_list (2 : ZMod 1494146082170996729339) [(474850798199, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_474850798199
  · simpa using (pow_eq_of_modularPow (n := 1494146082170996729339) (a := 2) (bits := 71)
      (exponent := 1494146082170996729338) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 1494146082170996729339) (a := 2) (bits := 71)
      (exponent := 3146559062) (residue := 268350843577666887087)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_347571569674043185765596936547 : Nat.Prime 347571569674043185765596936547 := by
  refine prime_from_partial_factor_list (2 : ZMod 347571569674043185765596936547) [(1494146082170996729339, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_1494146082170996729339
  · simpa using (pow_eq_of_modularPow (n := 347571569674043185765596936547) (a := 2) (bits := 99)
      (exponent := 347571569674043185765596936546) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 347571569674043185765596936547) (a := 2) (bits := 99)
      (exponent := 232622214) (residue := 144273381208249812890670833756)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_41556581584859030984269154611961743619460332939 : Nat.Prime 41556581584859030984269154611961743619460332939 := by
  refine prime_from_partial_factor_list (3 : ZMod 41556581584859030984269154611961743619460332939) [(347571569674043185765596936547, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_347571569674043185765596936547
  · simpa using (pow_eq_of_modularPow (n := 41556581584859030984269154611961743619460332939) (a := 3) (bits := 155)
      (exponent := 41556581584859030984269154611961743619460332938) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 41556581584859030984269154611961743619460332939) (a := 3) (bits := 155)
      (exponent := 119562660501350254) (residue := 29280707687068484550902441491440559879252037781)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_912631 : Nat.Prime 912631 := by
  refine prime_from_partial_factor_list (2 : ZMod 912631) [(1049, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 912631) (a := 2) (bits := 20)
      (exponent := 912630) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 912631) (a := 2) (bits := 20)
      (exponent := 870) (residue := 235405)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_5680156935617 : Nat.Prime 5680156935617 := by
  refine prime_from_partial_factor_list (3 : ZMod 5680156935617) [(912631, 1), (1231, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_912631
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 5680156935617) (a := 3) (bits := 43)
      (exponent := 5680156935616) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 5680156935617) (a := 3) (bits := 43)
        (exponent := 6223936) (residue := 5113498228283)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 5680156935617) (a := 3) (bits := 43)
        (exponent := 4614262336) (residue := 5616714501017)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_484769 : Nat.Prime 484769 := by
  refine prime_from_partial_factor_list (2 : ZMod 484769) [(15149, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 484769) (a := 2) (bits := 19)
      (exponent := 484768) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 484769) (a := 2) (bits := 19)
      (exponent := 32) (residue := 398725)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_20360299 : Nat.Prime 20360299 := by
  refine prime_from_partial_factor_list (2 : ZMod 20360299) [(484769, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_484769
  · simpa using (pow_eq_of_modularPow (n := 20360299) (a := 2) (bits := 25)
      (exponent := 20360298) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 20360299) (a := 2) (bits := 25)
      (exponent := 42) (residue := 18324114)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_5501285641 : Nat.Prime 5501285641 := by
  refine prime_from_partial_factor_list (3 : ZMod 5501285641) [(12157, 1), (419, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 5501285641) (a := 3) (bits := 33)
      (exponent := 5501285640) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 5501285641) (a := 3) (bits := 33)
        (exponent := 452520) (residue := 3494992519)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 5501285641) (a := 3) (bits := 33)
        (exponent := 13129560) (residue := 4139041459)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_2750642821 : Nat.Prime 2750642821 := by
  refine prime_from_partial_factor_list (2 : ZMod 2750642821) [(12157, 1), (419, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 2750642821) (a := 2) (bits := 32)
      (exponent := 2750642820) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 2750642821) (a := 2) (bits := 32)
        (exponent := 226260) (residue := 2053438275)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 2750642821) (a := 2) (bits := 32)
        (exponent := 6564780) (residue := 1826995380)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_8831861 : Nat.Prime 8831861 := by
  refine prime_from_partial_factor_list (2 : ZMod 8831861) [(2467, 1), (179, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 8831861) (a := 2) (bits := 24)
      (exponent := 8831860) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 8831861) (a := 2) (bits := 24)
        (exponent := 3580) (residue := 1869742)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 8831861) (a := 2) (bits := 24)
        (exponent := 49340) (residue := 2602410)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_334639213291 : Nat.Prime 334639213291 := by
  refine prime_from_partial_factor_list (3 : ZMod 334639213291) [(8831861, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_8831861
  · simpa using (pow_eq_of_modularPow (n := 334639213291) (a := 3) (bits := 39)
      (exponent := 334639213290) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 334639213291) (a := 3) (bits := 39)
      (exponent := 37890) (residue := 261829253198)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_160687 : Nat.Prime 160687 := by
  refine prime_from_partial_factor_list (2 : ZMod 160687) [(113, 1), (79, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 160687) (a := 2) (bits := 18)
      (exponent := 160686) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 160687) (a := 2) (bits := 18)
        (exponent := 1422) (residue := 119606)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 160687) (a := 2) (bits := 18)
        (exponent := 2034) (residue := 109045)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_2859264479 : Nat.Prime 2859264479 := by
  refine prime_from_partial_factor_list (2 : ZMod 2859264479) [(160687, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_160687
  · simpa using (pow_eq_of_modularPow (n := 2859264479) (a := 2) (bits := 32)
      (exponent := 2859264478) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 2859264479) (a := 2) (bits := 32)
      (exponent := 17794) (residue := 2138499490)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_434608200809 : Nat.Prime 434608200809 := by
  refine prime_from_partial_factor_list (2 : ZMod 434608200809) [(2859264479, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_2859264479
  · simpa using (pow_eq_of_modularPow (n := 434608200809) (a := 2) (bits := 39)
      (exponent := 434608200808) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 434608200809) (a := 2) (bits := 39)
      (exponent := 152) (residue := 194969932047)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_40397701481598169 : Nat.Prime 40397701481598169 := by
  refine prime_from_partial_factor_list (3 : ZMod 40397701481598169) [(434608200809, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_434608200809
  · simpa using (pow_eq_of_modularPow (n := 40397701481598169) (a := 3) (bits := 56)
      (exponent := 40397701481598168) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 40397701481598169) (a := 3) (bits := 56)
      (exponent := 92952) (residue := 31164189401385889)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_392477 : Nat.Prime 392477 := by
  refine prime_from_partial_factor_list (2 : ZMod 392477) [(131, 1), (107, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 392477) (a := 2) (bits := 19)
      (exponent := 392476) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 392477) (a := 2) (bits := 19)
        (exponent := 2996) (residue := 76786)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 392477) (a := 2) (bits := 19)
        (exponent := 3668) (residue := 31275)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_5784326027 : Nat.Prime 5784326027 := by
  refine prime_from_partial_factor_list (2 : ZMod 5784326027) [(392477, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_392477
  · simpa using (pow_eq_of_modularPow (n := 5784326027) (a := 2) (bits := 33)
      (exponent := 5784326026) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 5784326027) (a := 2) (bits := 33)
      (exponent := 14738) (residue := 4719912406)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_16981242584548819 : Nat.Prime 16981242584548819 := by
  refine prime_from_partial_factor_list (3 : ZMod 16981242584548819) [(5784326027, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_5784326027
  · simpa using (pow_eq_of_modularPow (n := 16981242584548819) (a := 3) (bits := 54)
      (exponent := 16981242584548818) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 16981242584548819) (a := 3) (bits := 54)
      (exponent := 2935734) (residue := 3175028648580139)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_155752053019 : Nat.Prime 155752053019 := by
  refine prime_from_partial_factor_list (3 : ZMod 155752053019) [(34687, 1), (1297, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 155752053019) (a := 3) (bits := 38)
      (exponent := 155752053018) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 155752053019) (a := 3) (bits := 38)
        (exponent := 4490214) (residue := 549883063)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 155752053019) (a := 3) (bits := 38)
        (exponent := 120086394) (residue := 144119591479)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_3947087 : Nat.Prime 3947087 := by
  refine prime_from_partial_factor_list (2 : ZMod 3947087) [(373, 1), (37, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 3947087) (a := 2) (bits := 22)
      (exponent := 3947086) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 3947087) (a := 2) (bits := 22)
        (exponent := 10582) (residue := 3885046)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 3947087) (a := 2) (bits := 22)
        (exponent := 106678) (residue := 2213779)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_37523786929 : Nat.Prime 37523786929 := by
  refine prime_from_partial_factor_list (3 : ZMod 37523786929) [(1741, 1), (433, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 37523786929) (a := 3) (bits := 36)
      (exponent := 37523786928) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 37523786929) (a := 3) (bits := 36)
        (exponent := 21553008) (residue := 4747243963)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 37523786929) (a := 3) (bits := 36)
        (exponent := 86660016) (residue := 16404394593)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_1936237 : Nat.Prime 1936237 := by
  refine prime_from_partial_factor_list (2 : ZMod 1936237) [(509, 1), (317, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 1936237) (a := 2) (bits := 21)
      (exponent := 1936236) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 1936237) (a := 2) (bits := 21)
        (exponent := 3804) (residue := 1645555)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 1936237) (a := 2) (bits := 21)
        (exponent := 6108) (residue := 967104)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_7744949 : Nat.Prime 7744949 := by
  refine prime_from_partial_factor_list (2 : ZMod 7744949) [(1936237, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_1936237
  · simpa using (pow_eq_of_modularPow (n := 7744949) (a := 2) (bits := 23)
      (exponent := 7744948) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 7744949) (a := 2) (bits := 23)
      (exponent := 4) (residue := 16)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_196331 : Nat.Prime 196331 := by
  refine prime_from_partial_factor_list (2 : ZMod 196331) [(677, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 196331) (a := 2) (bits := 18)
      (exponent := 196330) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 196331) (a := 2) (bits := 18)
      (exponent := 290) (residue := 129214)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_15826129842694553 : Nat.Prime 15826129842694553 := by
  refine prime_from_partial_factor_list (3 : ZMod 15826129842694553) [(7744949, 1), (196331, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_7744949
    · exact prime_196331
  · simpa using (pow_eq_of_modularPow (n := 15826129842694553) (a := 3) (bits := 54)
      (exponent := 15826129842694552) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 15826129842694553) (a := 3) (bits := 54)
        (exponent := 2043413048) (residue := 361705544836195)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 15826129842694553) (a := 3) (bits := 54)
        (exponent := 80609429192) (residue := 2555516352481806)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_4037573 : Nat.Prime 4037573 := by
  refine prime_from_partial_factor_list (2 : ZMod 4037573) [(13109, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 4037573) (a := 2) (bits := 22)
      (exponent := 4037572) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 4037573) (a := 2) (bits := 22)
      (exponent := 308) (residue := 3151437)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_135841 : Nat.Prime 135841 := by
  refine prime_from_partial_factor_list (2 : ZMod 135841) [(283, 1), (5, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 135841) (a := 2) (bits := 18)
      (exponent := 135840) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 135841) (a := 2) (bits := 18)
        (exponent := 480) (residue := 52576)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 135841) (a := 2) (bits := 18)
        (exponent := 27168) (residue := 82813)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_2445139 : Nat.Prime 2445139 := by
  refine prime_from_partial_factor_list (2 : ZMod 2445139) [(135841, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_135841
  · simpa using (pow_eq_of_modularPow (n := 2445139) (a := 2) (bits := 22)
      (exponent := 2445138) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 2445139) (a := 2) (bits := 22)
      (exponent := 18) (residue := 262144)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_53204563686868873577 : Nat.Prime 53204563686868873577 := by
  refine prime_from_partial_factor_list (3 : ZMod 53204563686868873577) [(4037573, 1), (2445139, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_4037573
    · exact prime_2445139
  · simpa using (pow_eq_of_modularPow (n := 53204563686868873577) (a := 3) (bits := 66)
      (exponent := 53204563686868873576) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 53204563686868873577) (a := 3) (bits := 66)
        (exponent := 13177362659912) (residue := 24351727651675651919)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 53204563686868873577) (a := 3) (bits := 66)
        (exponent := 21759320712184) (residue := 6964065303236387650)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_102725010187 : Nat.Prime 102725010187 := by
  refine prime_from_partial_factor_list (3 : ZMod 102725010187) [(24593, 1), (1321, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 102725010187) (a := 3) (bits := 37)
      (exponent := 102725010186) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 102725010187) (a := 3) (bits := 37)
        (exponent := 4177002) (residue := 74232907376)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 102725010187) (a := 3) (bits := 37)
        (exponent := 77763066) (residue := 99031084524)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_5992127227 : Nat.Prime 5992127227 := by
  refine prime_from_partial_factor_list (2 : ZMod 5992127227) [(95413, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 5992127227) (a := 2) (bits := 33)
      (exponent := 5992127226) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 5992127227) (a := 2) (bits := 33)
      (exponent := 62802) (residue := 2558590749)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_65721651425737 : Nat.Prime 65721651425737 := by
  refine prime_from_partial_factor_list (3 : ZMod 65721651425737) [(5992127227, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_5992127227
  · simpa using (pow_eq_of_modularPow (n := 65721651425737) (a := 3) (bits := 46)
      (exponent := 65721651425736) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 65721651425737) (a := 3) (bits := 46)
      (exponent := 10968) (residue := 40132434368431)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_150209 : Nat.Prime 150209 := by
  refine prime_from_partial_factor_list (2 : ZMod 150209) [(2347, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 150209) (a := 2) (bits := 18)
      (exponent := 150208) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 150209) (a := 2) (bits := 18)
      (exponent := 64) (residue := 136998)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_810098767097 : Nat.Prime 810098767097 := by
  refine prime_from_partial_factor_list (3 : ZMod 810098767097) [(150209, 1), (1373, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_150209
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 810098767097) (a := 3) (bits := 40)
      (exponent := 810098767096) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 810098767097) (a := 3) (bits := 40)
        (exponent := 5393144) (residue := 558853836639)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 810098767097) (a := 3) (bits := 40)
        (exponent := 590020952) (residue := 710780161694)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_20816599 : Nat.Prime 20816599 := by
  refine prime_from_partial_factor_list (2 : ZMod 20816599) [(541, 1), (53, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 20816599) (a := 2) (bits := 25)
      (exponent := 20816598) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 20816599) (a := 2) (bits := 25)
        (exponent := 38478) (residue := 13116882)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 20816599) (a := 2) (bits := 25)
        (exponent := 392766) (residue := 12012945)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_1956760307 : Nat.Prime 1956760307 := by
  refine prime_from_partial_factor_list (2 : ZMod 1956760307) [(20816599, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_20816599
  · simpa using (pow_eq_of_modularPow (n := 1956760307) (a := 2) (bits := 31)
      (exponent := 1956760306) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 1956760307) (a := 2) (bits := 31)
      (exponent := 94) (residue := 1362247007)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_362363 : Nat.Prime 362363 := by
  refine prime_from_partial_factor_list (2 : ZMod 362363) [(181, 1), (13, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 362363) (a := 2) (bits := 19)
      (exponent := 362362) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 362363) (a := 2) (bits := 19)
        (exponent := 2002) (residue := 35308)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 362363) (a := 2) (bits := 19)
        (exponent := 27874) (residue := 304237)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_18118151 : Nat.Prime 18118151 := by
  refine prime_from_partial_factor_list (2 : ZMod 18118151) [(362363, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_362363
  · simpa using (pow_eq_of_modularPow (n := 18118151) (a := 2) (bits := 25)
      (exponent := 18118150) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 18118151) (a := 2) (bits := 25)
      (exponent := 50) (residue := 9939977)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_266152819 : Nat.Prime 266152819 := by
  refine prime_from_partial_factor_list (3 : ZMod 266152819) [(96223, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 266152819) (a := 3) (bits := 28)
      (exponent := 266152818) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 266152819) (a := 3) (bits := 28)
      (exponent := 2766) (residue := 21702123)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_13307641 : Nat.Prime 13307641 := by
  refine prime_from_partial_factor_list (2 : ZMod 13307641) [(2579, 1), (43, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 13307641) (a := 2) (bits := 24)
      (exponent := 13307640) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 13307641) (a := 2) (bits := 24)
        (exponent := 5160) (residue := 7323016)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 13307641) (a := 2) (bits := 24)
        (exponent := 309480) (residue := 1866866)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_1818499 : Nat.Prime 1818499 := by
  refine prime_from_partial_factor_list (3 : ZMod 1818499) [(467, 1), (59, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 1818499) (a := 3) (bits := 21)
      (exponent := 1818498) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 1818499) (a := 3) (bits := 21)
        (exponent := 3894) (residue := 609020)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 1818499) (a := 3) (bits := 21)
        (exponent := 30822) (residue := 1462708)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_3356417 : Nat.Prime 3356417 := by
  refine prime_from_partial_factor_list (2 : ZMod 3356417) [(1873, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 3356417) (a := 2) (bits := 22)
      (exponent := 3356416) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 3356417) (a := 2) (bits := 22)
      (exponent := 1792) (residue := 3176069)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_1691634169 : Nat.Prime 1691634169 := by
  refine prime_from_partial_factor_list (2 : ZMod 1691634169) [(3356417, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_3356417
  · simpa using (pow_eq_of_modularPow (n := 1691634169) (a := 2) (bits := 31)
      (exponent := 1691634168) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 1691634169) (a := 2) (bits := 31)
      (exponent := 504) (residue := 644003463)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_1059697 : Nat.Prime 1059697 := by
  refine prime_from_partial_factor_list (2 : ZMod 1059697) [(223, 1), (11, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 1059697) (a := 2) (bits := 21)
      (exponent := 1059696) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 1059697) (a := 2) (bits := 21)
        (exponent := 4752) (residue := 170105)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 1059697) (a := 2) (bits := 21)
        (exponent := 96336) (residue := 645010)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_6797785819404701788129 : Nat.Prime 6797785819404701788129 := by
  refine prime_from_partial_factor_list (2 : ZMod 6797785819404701788129) [(1691634169, 1), (1059697, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_1691634169
    · exact prime_1059697
  · simpa using (pow_eq_of_modularPow (n := 6797785819404701788129) (a := 2) (bits := 73)
      (exponent := 6797785819404701788128) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 6797785819404701788129) (a := 2) (bits := 73)
        (exponent := 4018472754912) (residue := 2165111111841485723774)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 6797785819404701788129) (a := 2) (bits := 73)
        (exponent := 6414839165728224) (residue := 4965848661621318535098)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_121331538019146127595011121161387 : Nat.Prime 121331538019146127595011121161387 := by
  refine prime_from_partial_factor_list (3 : ZMod 121331538019146127595011121161387) [(6797785819404701788129, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_6797785819404701788129
  · simpa using (pow_eq_of_modularPow (n := 121331538019146127595011121161387) (a := 3) (bits := 107)
      (exponent := 121331538019146127595011121161386) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 121331538019146127595011121161387) (a := 3) (bits := 107)
      (exponent := 17848685034) (residue := 60958271726410244009714057849248)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_112804057 : Nat.Prime 112804057 := by
  refine prime_from_partial_factor_list (3 : ZMod 112804057) [(1423, 1), (367, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 112804057) (a := 3) (bits := 27)
      (exponent := 112804056) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 112804057) (a := 3) (bits := 27)
        (exponent := 79272) (residue := 107020354)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 112804057) (a := 3) (bits := 27)
        (exponent := 307368) (residue := 14746019)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_124783 : Nat.Prime 124783 := by
  refine prime_from_partial_factor_list (2 : ZMod 124783) [(2971, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 124783) (a := 2) (bits := 17)
      (exponent := 124782) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 124783) (a := 2) (bits := 17)
      (exponent := 42) (residue := 47190)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_499133 : Nat.Prime 499133 := by
  refine prime_from_partial_factor_list (2 : ZMod 499133) [(124783, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_124783
  · simpa using (pow_eq_of_modularPow (n := 499133) (a := 2) (bits := 19)
      (exponent := 499132) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 499133) (a := 2) (bits := 19)
      (exponent := 4) (residue := 16)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_1963384481 : Nat.Prime 1963384481 := by
  refine prime_from_partial_factor_list (2 : ZMod 1963384481) [(16741, 1), (733, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 1963384481) (a := 2) (bits := 31)
      (exponent := 1963384480) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 1963384481) (a := 2) (bits := 31)
        (exponent := 117280) (residue := 468791561)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 1963384481) (a := 2) (bits := 31)
        (exponent := 2678560) (residue := 1453630277)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_1548733385688649 : Nat.Prime 1548733385688649 := by
  refine prime_from_partial_factor_list (3 : ZMod 1548733385688649) [(1963384481, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_1963384481
  · simpa using (pow_eq_of_modularPow (n := 1548733385688649) (a := 3) (bits := 51)
      (exponent := 1548733385688648) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 1548733385688649) (a := 3) (bits := 51)
      (exponent := 788808) (residue := 885449225795970)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_152181510259 : Nat.Prime 152181510259 := by
  refine prime_from_partial_factor_list (3 : ZMod 152181510259) [(653, 1), (619, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 152181510259) (a := 3) (bits := 38)
      (exponent := 152181510258) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 152181510259) (a := 3) (bits := 38)
        (exponent := 233049786) (residue := 6167007408)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 152181510259) (a := 3) (bits := 38)
        (exponent := 245850582) (residue := 104704473089)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_52447489 : Nat.Prime 52447489 := by
  refine prime_from_partial_factor_list (3 : ZMod 52447489) [(1453, 1), (47, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 52447489) (a := 3) (bits := 26)
      (exponent := 52447488) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 52447489) (a := 3) (bits := 26)
        (exponent := 36096) (residue := 5591726)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 52447489) (a := 3) (bits := 26)
        (exponent := 1115904) (residue := 48999519)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_118241447 : Nat.Prime 118241447 := by
  refine prime_from_partial_factor_list (2 : ZMod 118241447) [(14747, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 118241447) (a := 2) (bits := 27)
      (exponent := 118241446) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 118241447) (a := 2) (bits := 27)
      (exponent := 8018) (residue := 32322816)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_143141 : Nat.Prime 143141 := by
  refine prime_from_partial_factor_list (2 : ZMod 143141) [(421, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 143141) (a := 2) (bits := 18)
      (exponent := 143140) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 143141) (a := 2) (bits := 18)
      (exponent := 340) (residue := 26063)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_87238974742151728369 : Nat.Prime 87238974742151728369 := by
  refine prime_from_partial_factor_list (3 : ZMod 87238974742151728369) [(118241447, 1), (143141, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_118241447
    · exact prime_143141
  · simpa using (pow_eq_of_modularPow (n := 87238974742151728369) (a := 3) (bits := 67)
      (exponent := 87238974742151728368) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 87238974742151728369) (a := 3) (bits := 67)
        (exponent := 737803680144) (residue := 46678978184927358308)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 87238974742151728369) (a := 3) (bits := 67)
        (exponent := 609461822553648) (residue := 68423662785145577669)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_583676251 : Nat.Prime 583676251 := by
  refine prime_from_partial_factor_list (3 : ZMod 583676251) [(491, 1), (317, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 583676251) (a := 3) (bits := 30)
      (exponent := 583676250) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 583676251) (a := 3) (bits := 30)
        (exponent := 1188750) (residue := 334730350)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 583676251) (a := 3) (bits := 30)
        (exponent := 1841250) (residue := 283667755)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_3373687 : Nat.Prime 3373687 := by
  refine prime_from_partial_factor_list (2 : ZMod 3373687) [(281, 1), (29, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 3373687) (a := 2) (bits := 22)
      (exponent := 3373686) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 3373687) (a := 2) (bits := 22)
        (exponent := 12006) (residue := 3005507)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 3373687) (a := 2) (bits := 22)
        (exponent := 116334) (residue := 535686)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_2766409845253 : Nat.Prime 2766409845253 := by
  refine prime_from_partial_factor_list (2 : ZMod 2766409845253) [(3373687, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_3373687
  · simpa using (pow_eq_of_modularPow (n := 2766409845253) (a := 2) (bits := 42)
      (exponent := 2766409845252) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 2766409845253) (a := 2) (bits := 42)
      (exponent := 819996) (residue := 2740228799341)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_98860422229961209 : Nat.Prime 98860422229961209 := by
  refine prime_from_partial_factor_list (3 : ZMod 98860422229961209) [(2766409845253, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_2766409845253
  · simpa using (pow_eq_of_modularPow (n := 98860422229961209) (a := 3) (bits := 57)
      (exponent := 98860422229961208) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 98860422229961209) (a := 3) (bits := 57)
      (exponent := 35736) (residue := 6858023857476255)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_12344417513 : Nat.Prime 12344417513 := by
  refine prime_from_partial_factor_list (3 : ZMod 12344417513) [(21149, 1), (1489, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 12344417513) (a := 3) (bits := 34)
      (exponent := 12344417512) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 12344417513) (a := 3) (bits := 34)
        (exponent := 583688) (residue := 762622420)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 12344417513) (a := 3) (bits := 34)
        (exponent := 8290408) (residue := 8005366106)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

end Erdos1052ExtraExponentClasses

#print axioms Erdos1052ExtraExponentClasses.prime_124123
#print axioms Erdos1052ExtraExponentClasses.prime_16384237
#print axioms Erdos1052ExtraExponentClasses.prime_98305423
#print axioms Erdos1052ExtraExponentClasses.prime_24656971
#print axioms Erdos1052ExtraExponentClasses.prime_1561512307516024940642967698779
#print axioms Erdos1052ExtraExponentClasses.prime_167553393621084508180871720014384259
#print axioms Erdos1052ExtraExponentClasses.prime_1453023029482044854944519555964740294049
#print axioms Erdos1052ExtraExponentClasses.prime_363257
#print axioms Erdos1052ExtraExponentClasses.prime_810861401403659
#print axioms Erdos1052ExtraExponentClasses.prime_337837
#print axioms Erdos1052ExtraExponentClasses.prime_1393915463
#print axioms Erdos1052ExtraExponentClasses.prime_1262887409479
#print axioms Erdos1052ExtraExponentClasses.prime_1292321638187455252994177180183
#print axioms Erdos1052ExtraExponentClasses.prime_126311
#print axioms Erdos1052ExtraExponentClasses.prime_406072181461
#print axioms Erdos1052ExtraExponentClasses.prime_42007034230754173811
#print axioms Erdos1052ExtraExponentClasses.prime_21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249
#print axioms Erdos1052ExtraExponentClasses.prime_858001
#print axioms Erdos1052ExtraExponentClasses.prime_121369
#print axioms Erdos1052ExtraExponentClasses.prime_5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731
#print axioms Erdos1052ExtraExponentClasses.prime_28046273581
#print axioms Erdos1052ExtraExponentClasses.prime_110491
#print axioms Erdos1052ExtraExponentClasses.prime_1643464247728189221623609
#print axioms Erdos1052ExtraExponentClasses.prime_179299534877
#print axioms Erdos1052ExtraExponentClasses.prime_155285743288572277679887
#print axioms Erdos1052ExtraExponentClasses.prime_1676281
#print axioms Erdos1052ExtraExponentClasses.prime_70084436712553223
#print axioms Erdos1052ExtraExponentClasses.prime_95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443
#print axioms Erdos1052ExtraExponentClasses.prime_374399
#print axioms Erdos1052ExtraExponentClasses.prime_1002640523
#print axioms Erdos1052ExtraExponentClasses.prime_4195047948233
#print axioms Erdos1052ExtraExponentClasses.prime_5609122817914313723820539
#print axioms Erdos1052ExtraExponentClasses.prime_215530409
#print axioms Erdos1052ExtraExponentClasses.prime_751727
#print axioms Erdos1052ExtraExponentClasses.prime_168386849
#print axioms Erdos1052ExtraExponentClasses.prime_93485380298571895397009
#print axioms Erdos1052ExtraExponentClasses.prime_1807447391779
#print axioms Erdos1052ExtraExponentClasses.prime_7618003
#print axioms Erdos1052ExtraExponentClasses.prime_110459
#print axioms Erdos1052ExtraExponentClasses.prime_489333371
#print axioms Erdos1052ExtraExponentClasses.prime_99759313
#print axioms Erdos1052ExtraExponentClasses.prime_53870029021
#print axioms Erdos1052ExtraExponentClasses.prime_6224050496636423881
#print axioms Erdos1052ExtraExponentClasses.prime_86937537337017568769809
#print axioms Erdos1052ExtraExponentClasses.prime_8159927869564849092796028544559
#print axioms Erdos1052ExtraExponentClasses.prime_6885357560205319573060633896800918448254904729193
#print axioms Erdos1052ExtraExponentClasses.prime_443418473521
#print axioms Erdos1052ExtraExponentClasses.prime_300012499
#print axioms Erdos1052ExtraExponentClasses.prime_635021
#print axioms Erdos1052ExtraExponentClasses.prime_58421933
#print axioms Erdos1052ExtraExponentClasses.prime_1533926272849
#print axioms Erdos1052ExtraExponentClasses.prime_16025741
#print axioms Erdos1052ExtraExponentClasses.prime_73205584889
#print axioms Erdos1052ExtraExponentClasses.prime_8573519
#print axioms Erdos1052ExtraExponentClasses.prime_1117889
#print axioms Erdos1052ExtraExponentClasses.prime_86124003836379527
#print axioms Erdos1052ExtraExponentClasses.prime_6975729612775483517844546731
#print axioms Erdos1052ExtraExponentClasses.prime_366994123
#print axioms Erdos1052ExtraExponentClasses.prime_269623
#print axioms Erdos1052ExtraExponentClasses.prime_2655094158137
#print axioms Erdos1052ExtraExponentClasses.prime_21240753265097
#print axioms Erdos1052ExtraExponentClasses.prime_9293424294571360217
#print axioms Erdos1052ExtraExponentClasses.prime_1081756861144651
#print axioms Erdos1052ExtraExponentClasses.prime_12550478467
#print axioms Erdos1052ExtraExponentClasses.prime_1330725593
#print axioms Erdos1052ExtraExponentClasses.prime_283979
#print axioms Erdos1052ExtraExponentClasses.prime_4668478921
#print axioms Erdos1052ExtraExponentClasses.prime_5045586197318561
#print axioms Erdos1052ExtraExponentClasses.prime_3138112889
#print axioms Erdos1052ExtraExponentClasses.prime_275969
#print axioms Erdos1052ExtraExponentClasses.prime_417817067
#print axioms Erdos1052ExtraExponentClasses.prime_191021
#print axioms Erdos1052ExtraExponentClasses.prime_1485778288798957523
#print axioms Erdos1052ExtraExponentClasses.prime_402133
#print axioms Erdos1052ExtraExponentClasses.prime_7102927740195899
#print axioms Erdos1052ExtraExponentClasses.prime_131147801
#print axioms Erdos1052ExtraExponentClasses.prime_48037657
#print axioms Erdos1052ExtraExponentClasses.prime_397237
#print axioms Erdos1052ExtraExponentClasses.prime_1588949
#print axioms Erdos1052ExtraExponentClasses.prime_29768460950472271
#print axioms Erdos1052ExtraExponentClasses.prime_30140194213
#print axioms Erdos1052ExtraExponentClasses.prime_252182368360125289180898199073630970779
#print axioms Erdos1052ExtraExponentClasses.prime_535070645969
#print axioms Erdos1052ExtraExponentClasses.prime_35534561977
#print axioms Erdos1052ExtraExponentClasses.prime_7496743
#print axioms Erdos1052ExtraExponentClasses.prime_224902291
#print axioms Erdos1052ExtraExponentClasses.prime_425796183929
#print axioms Erdos1052ExtraExponentClasses.prime_880060241
#print axioms Erdos1052ExtraExponentClasses.prime_11429309
#print axioms Erdos1052ExtraExponentClasses.prime_24651922299337
#print axioms Erdos1052ExtraExponentClasses.prime_586153
#print axioms Erdos1052ExtraExponentClasses.prime_26015176530521
#print axioms Erdos1052ExtraExponentClasses.prime_226073453
#print axioms Erdos1052ExtraExponentClasses.prime_3139909
#print axioms Erdos1052ExtraExponentClasses.prime_37678909
#print axioms Erdos1052ExtraExponentClasses.prime_3767891
#print axioms Erdos1052ExtraExponentClasses.prime_313991
#print axioms Erdos1052ExtraExponentClasses.prime_1551619
#print axioms Erdos1052ExtraExponentClasses.prime_3286329043
#print axioms Erdos1052ExtraExponentClasses.prime_1797773
#print axioms Erdos1052ExtraExponentClasses.prime_12144217
#print axioms Erdos1052ExtraExponentClasses.prime_437191813
#print axioms Erdos1052ExtraExponentClasses.prime_117598477011619
#print axioms Erdos1052ExtraExponentClasses.prime_224569
#print axioms Erdos1052ExtraExponentClasses.prime_2694829
#print axioms Erdos1052ExtraExponentClasses.prime_114584129081
#print axioms Erdos1052ExtraExponentClasses.prime_2178571
#print axioms Erdos1052ExtraExponentClasses.prime_13071427
#print axioms Erdos1052ExtraExponentClasses.prime_7681945177
#print axioms Erdos1052ExtraExponentClasses.prime_521881
#print axioms Erdos1052ExtraExponentClasses.prime_121398914459
#print axioms Erdos1052ExtraExponentClasses.prime_314468041
#print axioms Erdos1052ExtraExponentClasses.prime_415963
#print axioms Erdos1052ExtraExponentClasses.prime_22462003
#print axioms Erdos1052ExtraExponentClasses.prime_5297035427
#print axioms Erdos1052ExtraExponentClasses.prime_59301371
#print axioms Erdos1052ExtraExponentClasses.prime_2983620281
#print axioms Erdos1052ExtraExponentClasses.prime_130651
#print axioms Erdos1052ExtraExponentClasses.prime_474850798199
#print axioms Erdos1052ExtraExponentClasses.prime_1494146082170996729339
#print axioms Erdos1052ExtraExponentClasses.prime_347571569674043185765596936547
#print axioms Erdos1052ExtraExponentClasses.prime_41556581584859030984269154611961743619460332939
#print axioms Erdos1052ExtraExponentClasses.prime_912631
#print axioms Erdos1052ExtraExponentClasses.prime_5680156935617
#print axioms Erdos1052ExtraExponentClasses.prime_484769
#print axioms Erdos1052ExtraExponentClasses.prime_20360299
#print axioms Erdos1052ExtraExponentClasses.prime_5501285641
#print axioms Erdos1052ExtraExponentClasses.prime_2750642821
#print axioms Erdos1052ExtraExponentClasses.prime_8831861
#print axioms Erdos1052ExtraExponentClasses.prime_334639213291
#print axioms Erdos1052ExtraExponentClasses.prime_160687
#print axioms Erdos1052ExtraExponentClasses.prime_2859264479
#print axioms Erdos1052ExtraExponentClasses.prime_434608200809
#print axioms Erdos1052ExtraExponentClasses.prime_40397701481598169
#print axioms Erdos1052ExtraExponentClasses.prime_392477
#print axioms Erdos1052ExtraExponentClasses.prime_5784326027
#print axioms Erdos1052ExtraExponentClasses.prime_16981242584548819
#print axioms Erdos1052ExtraExponentClasses.prime_155752053019
#print axioms Erdos1052ExtraExponentClasses.prime_3947087
#print axioms Erdos1052ExtraExponentClasses.prime_37523786929
#print axioms Erdos1052ExtraExponentClasses.prime_1936237
#print axioms Erdos1052ExtraExponentClasses.prime_7744949
#print axioms Erdos1052ExtraExponentClasses.prime_196331
#print axioms Erdos1052ExtraExponentClasses.prime_15826129842694553
#print axioms Erdos1052ExtraExponentClasses.prime_4037573
#print axioms Erdos1052ExtraExponentClasses.prime_135841
#print axioms Erdos1052ExtraExponentClasses.prime_2445139
#print axioms Erdos1052ExtraExponentClasses.prime_53204563686868873577
#print axioms Erdos1052ExtraExponentClasses.prime_102725010187
#print axioms Erdos1052ExtraExponentClasses.prime_5992127227
#print axioms Erdos1052ExtraExponentClasses.prime_65721651425737
#print axioms Erdos1052ExtraExponentClasses.prime_150209
#print axioms Erdos1052ExtraExponentClasses.prime_810098767097
#print axioms Erdos1052ExtraExponentClasses.prime_20816599
#print axioms Erdos1052ExtraExponentClasses.prime_1956760307
#print axioms Erdos1052ExtraExponentClasses.prime_362363
#print axioms Erdos1052ExtraExponentClasses.prime_18118151
#print axioms Erdos1052ExtraExponentClasses.prime_266152819
#print axioms Erdos1052ExtraExponentClasses.prime_13307641
#print axioms Erdos1052ExtraExponentClasses.prime_1818499
#print axioms Erdos1052ExtraExponentClasses.prime_3356417
#print axioms Erdos1052ExtraExponentClasses.prime_1691634169
#print axioms Erdos1052ExtraExponentClasses.prime_1059697
#print axioms Erdos1052ExtraExponentClasses.prime_6797785819404701788129
#print axioms Erdos1052ExtraExponentClasses.prime_121331538019146127595011121161387
#print axioms Erdos1052ExtraExponentClasses.prime_112804057
#print axioms Erdos1052ExtraExponentClasses.prime_124783
#print axioms Erdos1052ExtraExponentClasses.prime_499133
#print axioms Erdos1052ExtraExponentClasses.prime_1963384481
#print axioms Erdos1052ExtraExponentClasses.prime_1548733385688649
#print axioms Erdos1052ExtraExponentClasses.prime_152181510259
#print axioms Erdos1052ExtraExponentClasses.prime_52447489
#print axioms Erdos1052ExtraExponentClasses.prime_118241447
#print axioms Erdos1052ExtraExponentClasses.prime_143141
#print axioms Erdos1052ExtraExponentClasses.prime_87238974742151728369
#print axioms Erdos1052ExtraExponentClasses.prime_583676251
#print axioms Erdos1052ExtraExponentClasses.prime_3373687
#print axioms Erdos1052ExtraExponentClasses.prime_2766409845253
#print axioms Erdos1052ExtraExponentClasses.prime_98860422229961209
#print axioms Erdos1052ExtraExponentClasses.prime_12344417513
