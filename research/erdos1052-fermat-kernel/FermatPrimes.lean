import Erdos1052Pocklington

namespace Erdos1052FermatPrimes

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem prime_2 : Nat.Prime 2 := by norm_num

theorem prime_7 : Nat.Prime 7 := by norm_num

theorem prime_449 : Nat.Prime 449 := by norm_num

theorem prime_3 : Nat.Prime 3 := by norm_num

theorem prime_181 : Nat.Prime 181 := by norm_num

theorem prime_52673 : Nat.Prime 52673 := by norm_num

theorem prime_1896229 : Nat.Prime 1896229 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 1896229)
    [(2, 2), (3, 2), (52673, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_52673
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 22) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 1896228)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 22) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 1634291)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 22) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 137776)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 22) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_18533742247 : Nat.Prime 18533742247 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (6 : ZMod 18533742247)
    [(2, 1), (3, 3), (181, 1), (1896229, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_181
    · exact prime_1896229
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 36) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 18533742246)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 36) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 17436423204)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 36) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 4318986892)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 36) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 16378712013)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 36) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 116503103764643)
    [(2, 1), (7, 1), (449, 1), (18533742247, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_449
    · exact prime_18533742247
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 48) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 116503103764642)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 48) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 10593569056013)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 48) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 12829831376547)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 48) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 65489195555553)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 48) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 59649589127497217)
    [(2, 9), (116503103764643, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_116503103764643
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 57) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 59649589127497216)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 57) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 20416608684428934)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 57) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_5 : Nat.Prime 5 := by norm_num

theorem prime_12497 : Nat.Prime 12497 := by norm_num

theorem prime_2203 : Nat.Prime 2203 := by norm_num

theorem prime_139 : Nat.Prime 139 := by norm_num

theorem prime_6939437 : Nat.Prime 6939437 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 6939437)
    [(2, 2), (7, 1), (139, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_139
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 24) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 6939436)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 24) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 4173844)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 24) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 4771566)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 24) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_55515497 : Nat.Prime 55515497 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 55515497)
    [(2, 3), (6939437, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_6939437
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 27) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 55515496)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 27) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 6561)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 27) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_733803839347 : Nat.Prime 733803839347 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 733803839347)
    [(2, 1), (3, 1), (2203, 1), (55515497, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2203
    · exact prime_55515497
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 41) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 733803839346)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 41) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 401179229705)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 41) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 589562106673)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 41) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 232562832822)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 41) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (21 : ZMod 5704689200685129054721)
    [(2, 9), (3, 5), (5, 1), (12497, 1), (733803839347, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_12497
    · exact prime_733803839347
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 74) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 5704689200685129054720)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 74) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 2079877874432748107725)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 74) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 10029027896913374990)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 74) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 1509085296944985134886)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 74) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 5188443542004454288865)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 74) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_157 : Nat.Prime 157 := by norm_num

theorem prime_719 : Nat.Prime 719 := by norm_num

theorem prime_3853149761 : Nat.Prime 3853149761 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (6 : ZMod 3853149761)
    [(2, 6), (5, 1), (719, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_719
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 33) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 3853149760)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 33) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 2694843562)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 33) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 803003822)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 33) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_1238926361552897 : Nat.Prime 1238926361552897 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 1238926361552897)
    [(2, 11), (157, 1), (3853149761, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_157
    · exact prime_3853149761
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 52) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 1238926361552896)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 52) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 196133765836405)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 52) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 437771075092802)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 52) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_2424833 : Nat.Prime 2424833 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 2424833)
    [(2, 16)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_2
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 23) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 2424832)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 23) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_19 : Nat.Prime 19 := by norm_num

theorem prime_47 : Nat.Prime 47 := by norm_num

theorem prime_11 : Nat.Prime 11 := by norm_num

theorem prime_82488781 : Nat.Prime 82488781 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 82488781)
    [(2, 2), (3, 5), (5, 1), (11, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 28) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 82488780)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 28) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 57396374)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 28) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 56830974)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 28) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 51329461)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 28) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_29 : Nat.Prime 29 := by norm_num

theorem prime_101 : Nat.Prime 101 := by norm_num

theorem prime_68659 : Nat.Prime 68659 := by norm_num

theorem prime_45177623 : Nat.Prime 45177623 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (5 : ZMod 45177623)
    [(2, 1), (7, 1), (47, 1), (68659, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_47
    · exact prime_68659
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 27) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 45177622)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 27) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 14785330)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 27) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 30471126)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 27) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 31952649)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 27) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_1084262953 : Nat.Prime 1084262953 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (5 : ZMod 1084262953)
    [(2, 3), (3, 1), (45177623, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_45177623
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 32) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 1084262952)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 32) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 436787980)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 32) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 675861078)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 32) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_1143290228161321 : Nat.Prime 1143290228161321 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (26 : ZMod 1143290228161321)
    [(2, 3), (3, 2), (5, 1), (29, 1), (101, 1), (1084262953, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_29
    · exact prime_101
    · exact prime_1084262953
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 52) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 1143290228161320)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 52) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 260577257675551)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 52) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 370779449339579)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 52) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 2679938418296)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 52) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 819007317473738)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 52) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 373054224392078)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 52) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_7455602825647884208337395736200454918783366342657 : Nat.Prime 7455602825647884208337395736200454918783366342657 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 7455602825647884208337395736200454918783366342657)
    [(2, 11), (19, 1), (47, 1), (82488781, 1), (1143290228161321, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_47
    · exact prime_82488781
    · exact prime_1143290228161321
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 164) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 7455602825647884208337395736200454918783366342656)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 164) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 2639299873746421553157559926558218531054539232441)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 164) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 3529220583469065669953047982269703888410914379642)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 164) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 3142289230055789257295498867157963154829087109647)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 164) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 6546000188509825874669636031994195250534297142415)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 164) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_1129 : Nat.Prime 1129 := by norm_num

theorem prime_26813 : Nat.Prime 26813 := by norm_num

theorem prime_71 : Nat.Prime 71 := by norm_num

theorem prime_163 : Nat.Prime 163 := by norm_num

theorem prime_40644377 : Nat.Prime 40644377 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 40644377)
    [(2, 3), (71, 1), (163, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_71
    · exact prime_163
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 27) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 40644376)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 27) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 25442710)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 27) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 17499756)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 27) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_1217 : Nat.Prime 1217 := by norm_num

theorem prime_5741 : Nat.Prime 5741 := by norm_num

theorem prime_8094811 : Nat.Prime 8094811 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 8094811)
    [(2, 1), (3, 1), (5, 1), (47, 1), (5741, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_47
    · exact prime_5741
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 24) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 8094810)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 24) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 6862708)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 24) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 2631452)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 24) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 510413)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 24) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 1378480)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 24) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_17338437577121 : Nat.Prime 17338437577121 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 17338437577121)
    [(2, 5), (5, 1), (11, 1), (1217, 1), (8094811, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_1217
    · exact prime_8094811
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 45) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 17338437577120)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 45) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 2574027711058)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 45) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 3790690569776)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 45) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 2082178703022)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 45) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 9092198128332)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 45) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_13 : Nat.Prime 13 := by norm_num

theorem prime_1531 : Nat.Prime 1531 := by norm_num

theorem prime_21737 : Nat.Prime 21737 := by norm_num

theorem prime_173897 : Nat.Prime 173897 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 173897)
    [(2, 3), (21737, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_21737
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 19) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 173896)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 19) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 6561)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 19) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_17 : Nat.Prime 17 := by norm_num

theorem prime_1746751 : Nat.Prime 1746751 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 1746751)
    [(2, 1), (3, 1), (5, 3), (17, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_17
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 22) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 1746750)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 22) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 517898)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 22) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 487620)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 22) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 1376807)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 22) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_37 : Nat.Prime 37 := by norm_num

theorem prime_5387 : Nat.Prime 5387 := by norm_num

theorem prime_204707 : Nat.Prime 204707 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 204707)
    [(2, 1), (19, 1), (5387, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_5387
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 19) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 204706)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 19) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 156412)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 19) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 8535)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 19) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_2865899 : Nat.Prime 2865899 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 2865899)
    [(2, 1), (7, 1), (204707, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_204707
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 23) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 2865898)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 23) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 884164)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 23) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 16384)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 23) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_12088361983 : Nat.Prime 12088361983 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (6 : ZMod 12088361983)
    [(2, 1), (3, 1), (19, 1), (37, 1), (2865899, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_37
    · exact prime_2865899
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 35) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 12088361982)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 35) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 8397513223)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 35) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 344226990)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 35) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 10997485938)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 35) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 6150420711)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 35) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_26041 : Nat.Prime 26041 := by norm_num

theorem prime_9446329 : Nat.Prime 9446329 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (17 : ZMod 9446329)
    [(2, 3), (3, 3), (101, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_101
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 25) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 9446328)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 25) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 3621981)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 25) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 817334)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 25) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_37785317 : Nat.Prime 37785317 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 37785317)
    [(2, 2), (9446329, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_9446329
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 27) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 37785316)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 27) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 16)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 27) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_7871739519977 : Nat.Prime 7871739519977 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 7871739519977)
    [(2, 3), (26041, 1), (37785317, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_26041
    · exact prime_37785317
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 44) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 7871739519976)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 44) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 2377914622235)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 44) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 6219481328172)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 44) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_1392542208042011209 : Nat.Prime 1392542208042011209 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (11 : ZMod 1392542208042011209)
    [(2, 3), (3, 5), (7, 1), (13, 1), (7871739519977, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_7871739519977
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 62) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 1392542208042011208)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 62) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 1323889047360435787)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 62) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 1390275753655900737)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 62) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 33292975013445151)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 62) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 550938922105417704)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 62) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_16975143302271505426897585653131126520182328037821729720833840187223 : Nat.Prime 16975143302271505426897585653131126520182328037821729720833840187223 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 16975143302271505426897585653131126520182328037821729720833840187223)
    [(2, 1), (3, 3), (13, 1), (1531, 1), (173897, 1), (1746751, 1), (12088361983, 1), (1392542208042011209, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_1531
    · exact prime_173897
    · exact prime_1746751
    · exact prime_12088361983
    · exact prime_1392542208042011209
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 225) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 16975143302271505426897585653131126520182328037821729720833840187222)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 225) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 16551487263227394992493822115803952733554461195694988499168667254598)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 225) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 8989255936473414604622131102248110941624496521437724369788988424279)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 225) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 14921563748633452877184157291285796049059835676801410476795648837357)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 225) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 8974603537500222574104601864001911179636191696158676756791479691939)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 225) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 11814250135451560265991647873429968131751834733677848679594938605722)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 225) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 16475144025112416332131040003851009380699632143742564476360573871225)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 225) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 4846561848866181928793024044205394442021217702840124476328854578985)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 225) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 : Nat.Prime 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737)
    [(2, 11), (1129, 1), (26813, 1), (40644377, 1), (17338437577121, 1), (16975143302271505426897585653131126520182328037821729720833840187223, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_1129
    · exact prime_26813
    · exact prime_40644377
    · exact prime_17338437577121
    · exact prime_16975143302271505426897585653131126520182328037821729720833840187223
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 330) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940736)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 330) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 212262065933750683815115953996057736759512178954046279005894052989396169089385287714388366340823321)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 330) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 701634503197219504631121406021703248833051054119609615061150809847719455528842015987526422627902240)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 330) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 576205876024718772788132307555945264315233631512930008651559801675390760226167793899193841292959458)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 330) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 129353920575489674452884548802353068518275311279663222524722358888287367500942258135297474022303840)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 330) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 264059416234626707409047724092590155375992082268564158330468466363582375279315660706394127416487670)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 330) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_11131 : Nat.Prime 11131 := by norm_num

theorem prime_45592577 : Nat.Prime 45592577 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 45592577)
    [(2, 12), (11131, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_11131
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 27) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 45592576)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 27) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 6181419)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 27) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_6487031809 : Nat.Prime 6487031809 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (7 : ZMod 6487031809)
    [(2, 14), (3, 2)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_3
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 34) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 6487031808)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 34) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 370700344)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 34) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_319489 : Nat.Prime 319489 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (23 : ZMod 319489)
    [(2, 13)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_2
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 20) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 319488)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 20) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_974849 : Nat.Prime 974849 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 974849)
    [(2, 13)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_2
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 21) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 974848)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 21) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_114689 : Nat.Prime 114689 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 114689)
    [(2, 14)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_2
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 18) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 114688)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 18) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_26017793 : Nat.Prime 26017793 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 26017793)
    [(2, 16)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_2
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 26) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 26017792)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 26) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_63766529 : Nat.Prime 63766529 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 63766529)
    [(2, 16)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact prime_2
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 27) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact Erdos1052Pocklington.unit_of_coprime_residue (r := 63766528)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 27) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_190274191361 : Nat.Prime 190274191361 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 190274191361)
    [(2, 14), (5, 1), (11, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 39) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 190274191360)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 39) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 143396534158)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 39) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 75995081630)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 39) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_53 : Nat.Prime 53 := by norm_num

theorem prime_1256132134125569 : Nat.Prime 1256132134125569 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 1256132134125569)
    [(2, 14), (7, 2), (53, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_53
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 52) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 1256132134125568)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 52) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 570934364061052)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 52) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 159358420649732)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 52) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_373 : Nat.Prime 373 := by norm_num

theorem prime_67003 : Nat.Prime 67003 := by norm_num

theorem prime_167988556341760475137 : Nat.Prime 167988556341760475137 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (5 : ZMod 167988556341760475137)
    [(2, 14), (3, 1), (373, 1), (67003, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_373
    · exact prime_67003
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 69) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 167988556341760475136)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 69) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 83677090702833273328)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 69) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 125490435045567633184)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 69) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 80297890431604984557)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 69) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_677 : Nat.Prime 677 := by norm_num

theorem prime_50527 : Nat.Prime 50527 := by norm_num

theorem prime_2021081 : Nat.Prime 2021081 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 2021081)
    [(2, 3), (5, 1), (50527, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_50527
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 22) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 2021080)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 22) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 719998)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 22) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 841231)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 22) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_91722533083549 : Nat.Prime 91722533083549 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (10 : ZMod 91722533083549)
    [(2, 2), (3, 1), (2021081, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2021081
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 48) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 91722533083548)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 48) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 3734035927748)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 48) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 67613535417156)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 48) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_3560841906445833920513 : Nat.Prime 3560841906445833920513 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 3560841906445833920513)
    [(2, 13), (7, 1), (677, 1), (91722533083549, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_677
    · exact prime_91722533083549
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 73) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 3560841906445833920512)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 73) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 3020034282294119301184)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 73) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 94449858441103718122)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 73) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 2621264577600180401753)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 73) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_31 : Nat.Prime 31 := by norm_num

theorem prime_487 : Nat.Prime 487 := by norm_num

theorem prime_199 : Nat.Prime 199 := by norm_num

theorem prime_1429 : Nat.Prime 1429 := by norm_num

theorem prime_1706227 : Nat.Prime 1706227 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 1706227)
    [(2, 1), (3, 1), (199, 1), (1429, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_199
    · exact prime_1429
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 22) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 1706226)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 22) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 1514078)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 22) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 281369)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 22) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 647330)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 22) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_3989 : Nat.Prime 3989 := by norm_num

theorem prime_166081 : Nat.Prime 166081 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (19 : ZMod 166081)
    [(2, 6), (3, 1), (5, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 19) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 166080)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 19) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 76103)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 19) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 33550)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 19) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_11924947963 : Nat.Prime 11924947963 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 11924947963)
    [(2, 1), (3, 2), (3989, 1), (166081, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3989
    · exact prime_166081
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 35) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 11924947962)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 35) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 3972471549)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 35) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 4945312616)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 35) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 10051019209)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 35) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_41 : Nat.Prime 41 := by norm_num

theorem prime_4651 : Nat.Prime 4651 := by norm_num

theorem prime_1435009 : Nat.Prime 1435009 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (17 : ZMod 1435009)
    [(2, 7), (3, 1), (37, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_37
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 22) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 1435008)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 22) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 60218)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 22) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 444832)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 22) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_25830163 : Nat.Prime 25830163 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 25830163)
    [(2, 1), (3, 2), (1435009, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1435009
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 26) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 25830162)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 26) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 18429414)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 26) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 262144)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 26) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_59 : Nat.Prime 59 := by norm_num

theorem prime_6553 : Nat.Prime 6553 := by norm_num

theorem prime_89413 : Nat.Prime 89413 := by norm_num

theorem prime_357653 : Nat.Prime 357653 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 357653)
    [(2, 2), (89413, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_89413
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 20) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 357652)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 20) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 16)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 20) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_4687400219 : Nat.Prime 4687400219 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 4687400219)
    [(2, 1), (6553, 1), (357653, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_6553
    · exact prime_357653
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 34) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 4687400218)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 34) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 4105952034)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 34) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 1527335334)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 34) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_19912076130313 : Nat.Prime 19912076130313 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (5 : ZMod 19912076130313)
    [(2, 3), (3, 2), (59, 1), (4687400219, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_59
    · exact prime_4687400219
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 46) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 19912076130312)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 46) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 16048441760621)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 46) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 9408471460177)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 46) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 3752605974404)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 46) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_716834740691269 : Nat.Prime 716834740691269 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (6 : ZMod 716834740691269)
    [(2, 2), (3, 2), (19912076130313, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19912076130313
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 51) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 716834740691268)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 51) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 234650752584350)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 51) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 472996368945539)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 51) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_28246612675007822109321610217 : Nat.Prime 28246612675007822109321610217 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 28246612675007822109321610217)
    [(2, 3), (41, 1), (4651, 1), (25830163, 1), (716834740691269, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_41
    · exact prime_4651
    · exact prime_25830163
    · exact prime_716834740691269
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 96) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 28246612675007822109321610216)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 96) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 11527239388441849243323825055)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 96) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 17738276704477278959159243556)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 96) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 24236531729162787794040605842)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 96) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 4528997649504690890805300249)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 96) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_17353230210429594579133099699123162989482444520899 : Nat.Prime 17353230210429594579133099699123162989482444520899 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (2 : ZMod 17353230210429594579133099699123162989482444520899)
    [(2, 1), (31, 1), (487, 1), (1706227, 1), (11924947963, 1), (28246612675007822109321610217, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_487
    · exact prime_1706227
    · exact prime_11924947963
    · exact prime_28246612675007822109321610217
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 165) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 17353230210429594579133099699123162989482444520898)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 165) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 16300914326523595187211460848001551559818962278602)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 165) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 2032365342231349638372645328424293994836821411824)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 165) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 2854248935135073127859843439676234488081102584083)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 165) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 6064052456067605618527468567770744683218465344185)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 165) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 1219042696048085015466284688409083563469549238471)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 165) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_568630647535356955169033410940867804839360742060818433 : Nat.Prime 568630647535356955169033410940867804839360742060818433 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 568630647535356955169033410940867804839360742060818433)
    [(2, 15), (17353230210429594579133099699123162989482444520899, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_17353230210429594579133099699123162989482444520899
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 180) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 568630647535356955169033410940867804839360742060818432)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 180) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 45603383669997439967375844133376049553691856610683059)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 180) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_2710954639361 : Nat.Prime 2710954639361 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 2710954639361)
    [(2, 16), (5, 1), (11, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 43) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 2710954639360)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 43) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 578004030706)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 43) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 1306675758872)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 43) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_73 : Nat.Prime 73 := by norm_num

theorem prime_563 : Nat.Prime 563 := by norm_num

theorem prime_1069660739759 : Nat.Prime 1069660739759 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (17 : ZMod 1069660739759)
    [(2, 1), (13, 1), (73, 1), (563, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_73
    · exact prime_563
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 41) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 1069660739758)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 41) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 1144950070)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 41) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 1061627935906)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 41) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 368040485674)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 41) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_2663848877152141313 : Nat.Prime 2663848877152141313 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 2663848877152141313)
    [(2, 17), (19, 1), (1069660739759, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_1069660739759
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 63) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 2663848877152141312)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 63) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 1712054958658763820)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 63) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 2177351900160986599)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 63) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_4363 : Nat.Prime 4363 := by norm_num

theorem prime_3603109844542291969 : Nat.Prime 3603109844542291969 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (11 : ZMod 3603109844542291969)
    [(2, 19), (3, 1), (4363, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_4363
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 63) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 3603109844542291968)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 63) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 2973996722402299057)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 63) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 3238387652942283588)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 63) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_51309697 : Nat.Prime 51309697 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (7 : ZMod 51309697)
    [(2, 7), (3, 1), (41, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_41
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 27) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 51309696)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 27) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 25976609)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 27) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 13417114)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 27) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

theorem prime_319546020820551643220672513 : Nat.Prime 319546020820551643220672513 := by
  refine Erdos1052Pocklington.prime_from_partial_factor_list (3 : ZMod 319546020820551643220672513)
    [(2, 19), (51309697, 1)] (by norm_num) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_51309697
  · exact Erdos1052Pocklington.pow_eq_of_modularPow (bits := 90) (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 319546020820551643220672512)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 90) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Erdos1052Pocklington.unit_of_coprime_residue (r := 162862747338489533094247094)
        (Erdos1052Pocklington.pow_eq_of_modularPow (bits := 90) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)

#print axioms prime_59649589127497217
#print axioms prime_5704689200685129054721
#print axioms prime_1238926361552897
#print axioms prime_2424833
#print axioms prime_7455602825647884208337395736200454918783366342657
#print axioms prime_741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737
#print axioms prime_45592577
#print axioms prime_6487031809
#print axioms prime_319489
#print axioms prime_974849
#print axioms prime_114689
#print axioms prime_26017793
#print axioms prime_63766529
#print axioms prime_190274191361
#print axioms prime_1256132134125569
#print axioms prime_167988556341760475137
#print axioms prime_3560841906445833920513
#print axioms prime_568630647535356955169033410940867804839360742060818433
#print axioms prime_2710954639361
#print axioms prime_2663848877152141313
#print axioms prime_3603109844542291969
#print axioms prime_319546020820551643220672513

end Erdos1052FermatPrimes
