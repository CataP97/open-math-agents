import LargeRowObstruction
import LucasCheck
import Mathlib.Tactic.NormNum.Prime

/-! Large-prime certificates for one group of width-28 residual endpoints. -/

namespace Erdos396FirstShell

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private theorem isPrime2 : Nat.Prime 2 := by norm_num
private theorem isPrime3 : Nat.Prime 3 := by norm_num
private theorem isPrime761 : Nat.Prime 761 := by norm_num
private theorem isPrime36529 : Nat.Prime 36529 := by
  refine Erdos396Eighteen.check_prime 36529 7 16 [(2, 4), (3, 1), (761, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime761
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime146117 : Nat.Prime 146117 := by
  refine Erdos396Eighteen.check_prime 146117 2 18 [(2, 2), (36529, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime36529
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime5 : Nat.Prime 5 := by norm_num
private theorem isPrime127 : Nat.Prime 127 := by norm_num
private theorem isPrime68581 : Nat.Prime 68581 := by
  refine Erdos396Eighteen.check_prime 68581 6 17 [(2, 2), (3, 3), (5, 1), (127, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
    · exact isPrime127
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime11 : Nat.Prime 11 := by norm_num
private theorem isPrime1667 : Nat.Prime 1667 := by norm_num
private theorem isPrime550111 : Nat.Prime 550111 := by
  refine Erdos396Eighteen.check_prime 550111 12 20 [(2, 1), (3, 1), (5, 1), (11, 1), (1667, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
    · exact isPrime11
    · exact isPrime1667
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime19 : Nat.Prime 19 := by norm_num
private theorem isPrime1811 : Nat.Prime 1811 := by norm_num
private theorem isPrime68819 : Nat.Prime 68819 := by
  refine Erdos396Eighteen.check_prime 68819 2 17 [(2, 1), (19, 1), (1811, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime19
    · exact isPrime1811
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime137639 : Nat.Prime 137639 := by
  refine Erdos396Eighteen.check_prime 137639 13 18 [(2, 1), (68819, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime68819
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime7 : Nat.Prime 7 := by norm_num
private theorem isPrime17 : Nat.Prime 17 := by norm_num
private theorem isPrime97 : Nat.Prime 97 := by norm_num
private theorem isPrime69259 : Nat.Prime 69259 := by
  refine Erdos396Eighteen.check_prime 69259 2 17 [(2, 1), (3, 1), (7, 1), (17, 1), (97, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime7
    · exact isPrime17
    · exact isPrime97
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime23 : Nat.Prime 23 := by norm_num
private theorem isPrime59 : Nat.Prime 59 := by norm_num
private theorem isPrime62423 : Nat.Prime 62423 := by
  refine Erdos396Eighteen.check_prime 62423 5 16 [(2, 1), (23, 2), (59, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime23
    · exact isPrime59
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime124847 : Nat.Prime 124847 := by
  refine Erdos396Eighteen.check_prime 124847 5 17 [(2, 1), (62423, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime62423
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime41 : Nat.Prime 41 := by norm_num
private theorem isPrime829 : Nat.Prime 829 := by norm_num
private theorem isPrime67979 : Nat.Prime 67979 := by
  refine Erdos396Eighteen.check_prime 67979 2 17 [(2, 1), (41, 1), (829, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime41
    · exact isPrime829
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime1511 : Nat.Prime 1511 := by norm_num
private theorem isPrime108793 : Nat.Prime 108793 := by
  refine Erdos396Eighteen.check_prime 108793 5 17 [(2, 3), (3, 2), (1511, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime1511
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime25601 : Nat.Prime 25601 := by
  refine Erdos396Eighteen.check_prime 25601 3 15 [(2, 10), (5, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime5
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime51203 : Nat.Prime 51203 := by
  refine Erdos396Eighteen.check_prime 51203 2 16 [(2, 1), (25601, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime25601
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime102407 : Nat.Prime 102407 := by
  refine Erdos396Eighteen.check_prime 102407 5 17 [(2, 1), (51203, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime51203
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime29 : Nat.Prime 29 := by norm_num
private theorem isPrime113 : Nat.Prime 113 := by norm_num
private theorem isPrime32771 : Nat.Prime 32771 := by
  refine Erdos396Eighteen.check_prime 32771 2 16 [(2, 1), (5, 1), (29, 1), (113, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime29
    · exact isPrime113
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime65543 : Nat.Prime 65543 := by
  refine Erdos396Eighteen.check_prime 65543 5 17 [(2, 1), (32771, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime32771
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime73 : Nat.Prime 73 := by norm_num
private theorem isPrime65993 : Nat.Prime 65993 := by
  refine Erdos396Eighteen.check_prime 65993 3 17 [(2, 3), (73, 1), (113, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime73
    · exact isPrime113
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime43 : Nat.Prime 43 := by norm_num
private theorem isPrime83 : Nat.Prime 83 := by norm_num
private theorem isPrime107071 : Nat.Prime 107071 := by
  refine Erdos396Eighteen.check_prime 107071 3 17 [(2, 1), (3, 1), (5, 1), (43, 1), (83, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
    · exact isPrime43
    · exact isPrime83
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime433 : Nat.Prime 433 := by norm_num
private theorem isPrime147221 : Nat.Prime 147221 := by
  refine Erdos396Eighteen.check_prime 147221 2 18 [(2, 2), (5, 1), (17, 1), (433, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime17
    · exact isPrime433
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime31 : Nat.Prime 31 := by norm_num
private theorem isPrime7193 : Nat.Prime 7193 := by
  refine Erdos396Eighteen.check_prime 7193 3 13 [(2, 3), (29, 1), (31, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime29
    · exact isPrime31
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime258949 : Nat.Prime 258949 := by
  refine Erdos396Eighteen.check_prime 258949 6 18 [(2, 2), (3, 2), (7193, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime7193
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime1063 : Nat.Prime 1063 := by norm_num
private theorem isPrime10631 : Nat.Prime 10631 := by
  refine Erdos396Eighteen.check_prime 10631 11 14 [(2, 1), (5, 1), (1063, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime1063
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime85049 : Nat.Prime 85049 := by
  refine Erdos396Eighteen.check_prime 85049 3 17 [(2, 3), (10631, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime10631
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime653 : Nat.Prime 653 := by norm_num
private theorem isPrime94033 : Nat.Prime 94033 := by
  refine Erdos396Eighteen.check_prime 94033 15 17 [(2, 4), (3, 2), (653, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime653
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime137 : Nat.Prime 137 := by norm_num
private theorem isPrime9043 : Nat.Prime 9043 := by
  refine Erdos396Eighteen.check_prime 9043 3 14 [(2, 1), (3, 1), (11, 1), (137, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime11
    · exact isPrime137
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime108517 : Nat.Prime 108517 := by
  refine Erdos396Eighteen.check_prime 108517 5 17 [(2, 2), (3, 1), (9043, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime9043
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime5843 : Nat.Prime 5843 := by
  refine Erdos396Eighteen.check_prime 5843 2 13 [(2, 1), (23, 1), (127, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime23
    · exact isPrime127
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime70117 : Nat.Prime 70117 := by
  refine Erdos396Eighteen.check_prime 70117 2 17 [(2, 2), (3, 1), (5843, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5843
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime179 : Nat.Prime 179 := by norm_num
private theorem isPrime20407 : Nat.Prime 20407 := by
  refine Erdos396Eighteen.check_prime 20407 5 15 [(2, 1), (3, 1), (19, 1), (179, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime19
    · exact isPrime179
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime81629 : Nat.Prime 81629 := by
  refine Erdos396Eighteen.check_prime 81629 2 17 [(2, 2), (20407, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime20407
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime112501 : Nat.Prime 112501 := by
  refine Erdos396Eighteen.check_prime 112501 10 17 [(2, 2), (3, 2), (5, 5)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime3061 : Nat.Prime 3061 := by norm_num
private theorem isPrime67343 : Nat.Prime 67343 := by
  refine Erdos396Eighteen.check_prime 67343 5 17 [(2, 1), (11, 1), (3061, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime11
    · exact isPrime3061
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

def largeW28Endpoints06 : List ℕ :=
  [2141052413, 2141052414, 2141167423, 2142682367, 2142763964, 2142942719, 2143747838, 2144329583, 2144854013, 2145221855, 2145222397, 2145300445, 2145300446, 2145381628, 2145381629, 2145893309, 2145910383, 2146296575, 2146303231, 2146357759, 2146561855, 2146597823, 2146631582, 2146692829]

theorem large_w28_excluded_06 {n W : ℕ} (wide : 28 ≤ W) (member : n ∈ largeW28Endpoints06) :
    ¬ n.descFactorial W ∣ n.centralBinom := by
  simp only [largeW28Endpoints06, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact large_prime_window_obstruction isPrime146117 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2141052413 % 146117 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime146117 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2141052414 % 146117 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime68581 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2141167423 % 68581 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime550111 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2142682367 % 550111 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime137639 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2142763964 % 137639 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime69259 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2142942719 % 69259 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime124847 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2143747838 % 124847 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime67979 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2144329583 % 67979 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime108793 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2144854013 % 108793 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime102407 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2145221855 % 102407 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime65543 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2145222397 % 65543 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime65993 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2145300445 % 65993 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime65993 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2145300446 % 65993 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime107071 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2145381628 % 107071 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime107071 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2145381629 % 107071 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime147221 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2145893309 % 147221 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime258949 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2145910383 % 258949 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime85049 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2146296575 % 85049 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime94033 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2146303231 % 94033 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime108517 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2146357759 % 108517 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime70117 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2146561855 % 70117 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime81629 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2146597823 % 81629 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime112501 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2146631582 % 112501 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime67343 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2146692829 % 67343 < 28) wide) (by decide +kernel)

end Erdos396FirstShell

#print axioms Erdos396FirstShell.large_w28_excluded_06
