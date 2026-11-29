import Erdos1052PocklingtonPow

namespace Erdos1052Class409

open Erdos1052Pocklington

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_2215559895519021440219 : Nat.Prime 2215559895519021440219 := by
  refine prime_from_partial_factor_list (2 : ZMod 2215559895519021440219) [(2216611, 1), (4643593, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 2215559895519021440219) (a := 2) (bits := 71)
      (exponent := 2215559895519021440218) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 2215559895519021440219) (a := 2) (bits := 71)
        (exponent := 999525805619038) (residue := 2061247776838817749616)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 2215559895519021440219) (a := 2) (bits := 71)
        (exponent := 477121895807626) (residue := 1743328227015456420489)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_15693914088789197333748406063 : Nat.Prime 15693914088789197333748406063 := by
  refine prime_from_partial_factor_list (2 : ZMod 15693914088789197333748406063) [(2215559895519021440219, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_2215559895519021440219
  · simpa using (pow_eq_of_modularPow (n := 15693914088789197333748406063) (a := 2) (bits := 94)
      (exponent := 15693914088789197333748406062) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 15693914088789197333748406063) (a := 2) (bits := 94)
      (exponent := 7083498) (residue := 2282427867189564080443373415)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_62775656355156789334993624253 : Nat.Prime 62775656355156789334993624253 := by
  refine prime_from_partial_factor_list (2 : ZMod 62775656355156789334993624253) [(15693914088789197333748406063, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_15693914088789197333748406063
  · simpa using (pow_eq_of_modularPow (n := 62775656355156789334993624253) (a := 2) (bits := 96)
      (exponent := 62775656355156789334993624252) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 62775656355156789334993624253) (a := 2) (bits := 96)
      (exponent := 4) (residue := 16)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_18791937710720575305760721588966789412396307 : Nat.Prime 18791937710720575305760721588966789412396307 := by
  refine prime_from_partial_factor_list (3 : ZMod 18791937710720575305760721588966789412396307) [(62775656355156789334993624253, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_62775656355156789334993624253
  · simpa using (pow_eq_of_modularPow (n := 18791937710720575305760721588966789412396307) (a := 3) (bits := 144)
      (exponent := 18791937710720575305760721588966789412396306) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 18791937710720575305760721588966789412396307) (a := 3) (bits := 144)
      (exponent := 299350716532602) (residue := 12542012648208481620567780427268405145354770)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_32873221 : Nat.Prime 32873221 := by
  refine prime_from_partial_factor_list (2 : ZMod 32873221) [(181, 1), (1009, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 32873221) (a := 2) (bits := 25)
      (exponent := 32873220) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 32873221) (a := 2) (bits := 25)
        (exponent := 181620) (residue := 12387021)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 32873221) (a := 2) (bits := 25)
        (exponent := 32580) (residue := 12593962)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_369054083513 : Nat.Prime 369054083513 := by
  refine prime_from_partial_factor_list (2 : ZMod 369054083513) [(4220269, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    norm_num
  · simpa using (pow_eq_of_modularPow (n := 369054083513) (a := 2) (bits := 39)
      (exponent := 369054083512) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 369054083513) (a := 2) (bits := 39)
      (exponent := 87448) (residue := 47498326392)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_424255915796187428893811 : Nat.Prime 424255915796187428893811 := by
  refine prime_from_partial_factor_list (3 : ZMod 424255915796187428893811) [(32873221, 1), (369054083513, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_32873221
    · exact prime_369054083513
  · simpa using (pow_eq_of_modularPow (n := 424255915796187428893811) (a := 3) (bits := 79)
      (exponent := 424255915796187428893810) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 424255915796187428893811) (a := 3) (bits := 79)
        (exponent := 12905821300449610) (residue := 196497202157317748630331)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 424255915796187428893811) (a := 3) (bits := 79)
        (exponent := 1149576538370) (residue := 122734850756577791588151)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_22165207135937 : Nat.Prime 22165207135937 := by
  refine prime_from_partial_factor_list (2 : ZMod 22165207135937) [(1217, 1), (431833, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 22165207135937) (a := 2) (bits := 45)
      (exponent := 22165207135936) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 22165207135937) (a := 2) (bits := 45)
        (exponent := 18212988608) (residue := 22114791787593)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 22165207135937) (a := 2) (bits := 45)
        (exponent := 51328192) (residue := 16006847955650)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_20390349929234344504446761 : Nat.Prime 20390349929234344504446761 := by
  refine prime_from_partial_factor_list (2 : ZMod 20390349929234344504446761) [(22165207135937, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_22165207135937
  · simpa using (pow_eq_of_modularPow (n := 20390349929234344504446761) (a := 2) (bits := 85)
      (exponent := 20390349929234344504446760) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 20390349929234344504446761) (a := 2) (bits := 85)
      (exponent := 919925981480) (residue := 16609657601402458969883950)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_3803909572078746837295094051706948091 : Nat.Prime 3803909572078746837295094051706948091 := by
  refine prime_from_partial_factor_list (3 : ZMod 3803909572078746837295094051706948091) [(20390349929234344504446761, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_20390349929234344504446761
  · simpa using (pow_eq_of_modularPow (n := 3803909572078746837295094051706948091) (a := 3) (bits := 122)
      (exponent := 3803909572078746837295094051706948090) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 3803909572078746837295094051706948091) (a := 3) (bits := 122)
      (exponent := 186554403690) (residue := 3663157407437990621688508605178688704)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

end Erdos1052Class409

#print axioms Erdos1052Class409.prime_2215559895519021440219
#print axioms Erdos1052Class409.prime_15693914088789197333748406063
#print axioms Erdos1052Class409.prime_62775656355156789334993624253
#print axioms Erdos1052Class409.prime_18791937710720575305760721588966789412396307
#print axioms Erdos1052Class409.prime_32873221
#print axioms Erdos1052Class409.prime_369054083513
#print axioms Erdos1052Class409.prime_424255915796187428893811
#print axioms Erdos1052Class409.prime_22165207135937
#print axioms Erdos1052Class409.prime_20390349929234344504446761
#print axioms Erdos1052Class409.prime_3803909572078746837295094051706948091
