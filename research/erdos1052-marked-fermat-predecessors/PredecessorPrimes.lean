import Erdos1052Pocklington

namespace Erdos1052PredecessorPrimes

theorem prime_2 : Nat.Prime 2 := by norm_num

theorem prime_17 : Nat.Prime 17 := by norm_num

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_274177 : Nat.Prime 274177 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (5 : ZMod 274177)
    [(2, 8), (17, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_17
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 20) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 274176)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 20) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 216812)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 20) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_16657 : Nat.Prime 16657 := by norm_num

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_166571 : Nat.Prime 166571 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 166571)
    [(16657, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_16657
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 19) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 1024)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 19) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_2998279 : Nat.Prime 2998279 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 2998279)
    [(166571, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_166571
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 23) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 262144)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 23) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_373 : Nat.Prime 373 := by norm_num

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 67280421310721)
    [(2998279, 1), (373, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2998279
    · exact prime_373
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 47) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 61150258807256)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 47) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 65541179653181)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 47) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_52673 : Nat.Prime 52673 := by norm_num

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_1896229 : Nat.Prime 1896229 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 1896229)
    [(52673, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_52673
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 22) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 137776)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 22) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_18533742247 : Nat.Prime 18533742247 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 18533742247)
    [(1896229, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_1896229
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 36) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 3936126951)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 36) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 116503103764643)
    [(18533742247, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_18533742247
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 48) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 65489195555553)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 48) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 59649589127497217)
    [(116503103764643, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_116503103764643
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 57) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 20416608684428934)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 57) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_1783 : Nat.Prime 1783 := by norm_num

theorem prime_139 : Nat.Prime 139 := by norm_num

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_6939437 : Nat.Prime 6939437 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 6939437)
    [(1783, 1), (139, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_1783
    · exact prime_139
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 24) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 1814079)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 24) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 4771566)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 24) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_55515497 : Nat.Prime 55515497 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 55515497)
    [(6939437, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_6939437
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 27) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 256)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 27) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_733803839347 : Nat.Prime 733803839347 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 733803839347)
    [(55515497, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_55515497
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 41) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 232562832822)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 41) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 5704689200685129054721)
    [(733803839347, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_733803839347
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 74) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 2500924644267550558592)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 74) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_39929 : Nat.Prime 39929 := by norm_num

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_1677019 : Nat.Prime 1677019 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 1677019)
    [(39929, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_39929
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 22) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 456882)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 22) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_6761 : Nat.Prime 6761 := by norm_num

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_933019 : Nat.Prime 933019 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 933019)
    [(6761, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_6761
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 21) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 512959)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 21) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_324942424281449593 : Nat.Prime 324942424281449593 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 324942424281449593)
    [(1677019, 1), (933019, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_1677019
    · exact prime_933019
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 60) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 120811418611866082)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 60) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 101938340101277781)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 60) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_407477800048937789623 : Nat.Prime 407477800048937789623 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 407477800048937789623)
    [(324942424281449593, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_324942424281449593
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 70) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 253482253216396227225)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 70) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

end Erdos1052PredecessorPrimes

#print axioms Erdos1052PredecessorPrimes.prime_274177

#print axioms Erdos1052PredecessorPrimes.prime_67280421310721

#print axioms Erdos1052PredecessorPrimes.prime_59649589127497217

#print axioms Erdos1052PredecessorPrimes.prime_5704689200685129054721

#print axioms Erdos1052PredecessorPrimes.prime_407477800048937789623
