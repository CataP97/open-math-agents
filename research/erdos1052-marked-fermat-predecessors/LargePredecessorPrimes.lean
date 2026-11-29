import Erdos1052Pocklington

namespace Erdos1052LargePredecessorPrimes

theorem prime_16747 : Nat.Prime 16747 := by norm_num

theorem prime_719 : Nat.Prime 719 := by norm_num

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_3853149761 : Nat.Prime 3853149761 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 3853149761)
    [(16747, 1), (719, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_16747
    · exact prime_719
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 33) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 2744262437)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 33) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 1872278538)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 33) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_1238926361552897 : Nat.Prime 1238926361552897 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 1238926361552897)
    [(3853149761, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_3853149761
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 52) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 437771075092802)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 52) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_29 : Nat.Prime 29 := by norm_num

theorem prime_283 : Nat.Prime 283 := by norm_num

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_10948139 : Nat.Prime 10948139 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 10948139)
    [(29, 2), (283, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_29
    · exact prime_283
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 25) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 7332951)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 25) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 1301661)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 25) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_6130957841 : Nat.Prime 6130957841 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 6130957841)
    [(10948139, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_10948139
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 34) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 343502090)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 34) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_220714482277 : Nat.Prime 220714482277 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 220714482277)
    [(6130957841, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_6130957841
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 39) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 68719476736)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 39) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_9243081088796207 : Nat.Prime 9243081088796207 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 9243081088796207)
    [(220714482277, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_220714482277
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 55) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 2272902133103912)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 55) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_199 : Nat.Prime 199 := by norm_num

theorem prime_3 : Nat.Prime 3 := by norm_num

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_100297 : Nat.Prime 100297 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 100297)
    [(199, 1), (3, 2)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_199
    · exact prime_3
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 18) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 23578)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 18) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 62984)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 18) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_1604753 : Nat.Prime 1604753 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 1604753)
    [(100297, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_100297
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 22) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 65536)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 22) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_41723579 : Nat.Prime 41723579 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 41723579)
    [(1604753, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_1604753
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 27) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 25385285)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 27) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_83447159 : Nat.Prime 83447159 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 83447159)
    [(41723579, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_41723579
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 28) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 4)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 28) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_25353082741699 : Nat.Prime 25353082741699 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 25353082741699)
    [(83447159, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_83447159
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 46) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 18800649653813)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 46) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_1057372046781162536274034354686893329625329 : Nat.Prime 1057372046781162536274034354686893329625329 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 1057372046781162536274034354686893329625329)
    [(9243081088796207, 1), (25353082741699, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_9243081088796207
    · exact prime_25353082741699
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 141) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 573712587599096543013594005640127396496092)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 141) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 301242753211723968424895194594146065584167)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 141) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_93461639715357977769163558199606896584051237541638188580280321 : Nat.Prime 93461639715357977769163558199606896584051237541638188580280321 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 93461639715357977769163558199606896584051237541638188580280321)
    [(1057372046781162536274034354686893329625329, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_1057372046781162536274034354686893329625329
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 207) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 73220400250843860425616746354045941528994042253571182689917396)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 207) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_16069 : Nat.Prime 16069 := by norm_num

theorem prime_6173 : Nat.Prime 6173 := by norm_num

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_595163623 : Nat.Prime 595163623 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 595163623)
    [(16069, 1), (6173, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_16069
    · exact prime_6173
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 31) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 181493141)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 31) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 401633600)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 31) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_2324748392237119 : Nat.Prime 2324748392237119 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 2324748392237119)
    [(595163623, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_595163623
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 53) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 1447015880030434)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 53) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_173 : Nat.Prime 173 := by norm_num

theorem prime_13 : Nat.Prime 13 := by norm_num

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_11051587 : Nat.Prime 11051587 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 11051587)
    [(173, 1), (13, 2)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_173
    · exact prime_13
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 25) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 3080915)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 25) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 9828796)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 25) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_2084307205027 : Nat.Prime 2084307205027 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 2084307205027)
    [(11051587, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_11051587
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 42) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 1979215814395)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 42) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_1396485827368091 : Nat.Prime 1396485827368091 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 1396485827368091)
    [(2084307205027, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_2084307205027
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 52) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 662764787696835)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 52) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_6858383112618019943789085627966716441736433191317 : Nat.Prime 6858383112618019943789085627966716441736433191317 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 6858383112618019943789085627966716441736433191317)
    [(2324748392237119, 1), (1396485827368091, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2324748392237119
    · exact prime_1396485827368091
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 164) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 4303883149006320675026614258590116262887128323907)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 164) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 6473569865026091891118402395272311181649418015168)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 164) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_281 : Nat.Prime 281 := by norm_num

theorem prime_239 : Nat.Prime 239 := by norm_num

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_35217776647 : Nat.Prime 35217776647 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 35217776647)
    [(281, 1), (3, 5), (239, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_281
    · exact prime_3
    · exact prime_239
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 37) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 4282241378)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 37) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 10135205628)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 37) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 15576306901)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 37) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_47024113654586987 : Nat.Prime 47024113654586987 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 47024113654586987)
    [(35217776647, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_35217776647
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 57) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 13633281727287319)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 57) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem prime_13793476527666135489124403358859 : Nat.Prime 13793476527666135489124403358859 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 13793476527666135489124403358859)
    [(47024113654586987, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_47024113654586987
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 105) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 4054747333315829308505914230742)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 105) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

end Erdos1052LargePredecessorPrimes

#print axioms Erdos1052LargePredecessorPrimes.prime_1238926361552897

#print axioms Erdos1052LargePredecessorPrimes.prime_93461639715357977769163558199606896584051237541638188580280321

#print axioms Erdos1052LargePredecessorPrimes.prime_6858383112618019943789085627966716441736433191317

#print axioms Erdos1052LargePredecessorPrimes.prime_13793476527666135489124403358859
