import LargeRowObstruction
import LucasCheck
import Mathlib.Tactic.NormNum.Prime

/-! Large-prime certificates for one group of width-28 residual endpoints. -/

namespace Erdos396FirstShell

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private theorem isPrime2 : Nat.Prime 2 := by norm_num
private theorem isPrime61 : Nat.Prime 61 := by norm_num
private theorem isPrime67 : Nat.Prime 67 := by norm_num
private theorem isPrime65393 : Nat.Prime 65393 := by
  refine Erdos396Eighteen.check_prime 65393 3 16 [(2, 4), (61, 1), (67, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime61
    · exact isPrime67
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime3 : Nat.Prime 3 := by norm_num
private theorem isPrime7 : Nat.Prime 7 := by norm_num
private theorem isPrime277 : Nat.Prime 277 := by norm_num
private theorem isPrime81439 : Nat.Prime 81439 := by
  refine Erdos396Eighteen.check_prime 81439 3 17 [(2, 1), (3, 1), (7, 2), (277, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime7
    · exact isPrime277
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime5 : Nat.Prime 5 := by norm_num
private theorem isPrime2749 : Nat.Prime 2749 := by norm_num
private theorem isPrime82471 : Nat.Prime 82471 := by
  refine Erdos396Eighteen.check_prime 82471 3 17 [(2, 1), (3, 1), (5, 1), (2749, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
    · exact isPrime2749
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime17 : Nat.Prime 17 := by norm_num
private theorem isPrime89 : Nat.Prime 89 := by norm_num
private theorem isPrime15131 : Nat.Prime 15131 := by
  refine Erdos396Eighteen.check_prime 15131 2 14 [(2, 1), (5, 1), (17, 1), (89, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime17
    · exact isPrime89
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime90787 : Nat.Prime 90787 := by
  refine Erdos396Eighteen.check_prime 90787 3 17 [(2, 1), (3, 1), (15131, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime15131
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime13 : Nat.Prime 13 := by norm_num
private theorem isPrime93601 : Nat.Prime 93601 := by
  refine Erdos396Eighteen.check_prime 93601 22 17 [(2, 5), (3, 2), (5, 2), (13, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
    · exact isPrime13
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime29 : Nat.Prime 29 := by norm_num
private theorem isPrime1609 : Nat.Prime 1609 := by norm_num
private theorem isPrime93323 : Nat.Prime 93323 := by
  refine Erdos396Eighteen.check_prime 93323 2 17 [(2, 1), (29, 1), (1609, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime29
    · exact isPrime1609
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime11 : Nat.Prime 11 := by norm_num
private theorem isPrime613 : Nat.Prime 613 := by norm_num
private theorem isPrime80917 : Nat.Prime 80917 := by
  refine Erdos396Eighteen.check_prime 80917 6 17 [(2, 2), (3, 1), (11, 1), (613, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime11
    · exact isPrime613
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime1759 : Nat.Prime 1759 := by norm_num
private theorem isPrime112577 : Nat.Prime 112577 := by
  refine Erdos396Eighteen.check_prime 112577 3 17 [(2, 6), (1759, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime1759
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime401 : Nat.Prime 401 := by norm_num
private theorem isPrime44111 : Nat.Prime 44111 := by
  refine Erdos396Eighteen.check_prime 44111 7 16 [(2, 1), (5, 1), (11, 1), (401, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime11
    · exact isPrime401
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime88223 : Nat.Prime 88223 := by
  refine Erdos396Eighteen.check_prime 88223 5 17 [(2, 1), (44111, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime44111
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime80803 : Nat.Prime 80803 := by
  refine Erdos396Eighteen.check_prime 80803 2 17 [(2, 1), (3, 2), (67, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime67
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime2713 : Nat.Prime 2713 := by norm_num
private theorem isPrime113947 : Nat.Prime 113947 := by
  refine Erdos396Eighteen.check_prime 113947 2 17 [(2, 1), (3, 1), (7, 1), (2713, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime7
    · exact isPrime2713
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime139 : Nat.Prime 139 := by norm_num
private theorem isPrime251 : Nat.Prime 251 := by norm_num
private theorem isPrime69779 : Nat.Prime 69779 := by
  refine Erdos396Eighteen.check_prime 69779 2 17 [(2, 1), (139, 1), (251, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime139
    · exact isPrime251
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime811 : Nat.Prime 811 := by norm_num
private theorem isPrime202751 : Nat.Prime 202751 := by
  refine Erdos396Eighteen.check_prime 202751 23 18 [(2, 1), (5, 3), (811, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime811
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime353 : Nat.Prime 353 := by norm_num
private theorem isPrime372769 : Nat.Prime 372769 := by
  refine Erdos396Eighteen.check_prime 372769 17 19 [(2, 5), (3, 1), (11, 1), (353, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime11
    · exact isPrime353
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime31 : Nat.Prime 31 := by norm_num
private theorem isPrime104161 : Nat.Prime 104161 := by
  refine Erdos396Eighteen.check_prime 104161 19 17 [(2, 5), (3, 1), (5, 1), (7, 1), (31, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
    · exact isPrime7
    · exact isPrime31
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime3617 : Nat.Prime 3617 := by norm_num
private theorem isPrime72341 : Nat.Prime 72341 := by
  refine Erdos396Eighteen.check_prime 72341 2 17 [(2, 2), (5, 1), (3617, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime3617
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime163 : Nat.Prime 163 := by norm_num
private theorem isPrime78893 : Nat.Prime 78893 := by
  refine Erdos396Eighteen.check_prime 78893 2 17 [(2, 2), (11, 2), (163, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime11
    · exact isPrime163
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime647 : Nat.Prime 647 := by norm_num
private theorem isPrime77641 : Nat.Prime 77641 := by
  refine Erdos396Eighteen.check_prime 77641 13 17 [(2, 3), (3, 1), (5, 1), (647, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
    · exact isPrime647
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime23 : Nat.Prime 23 := by norm_num
private theorem isPrime1289 : Nat.Prime 1289 := by norm_num
private theorem isPrime118589 : Nat.Prime 118589 := by
  refine Erdos396Eighteen.check_prime 118589 2 17 [(2, 2), (23, 1), (1289, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime23
    · exact isPrime1289
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime1699 : Nat.Prime 1699 := by norm_num
private theorem isPrime67961 : Nat.Prime 67961 := by
  refine Erdos396Eighteen.check_prime 67961 3 17 [(2, 3), (5, 1), (1699, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime1699
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime1231 : Nat.Prime 1231 := by norm_num
private theorem isPrime162493 : Nat.Prime 162493 := by
  refine Erdos396Eighteen.check_prime 162493 5 18 [(2, 2), (3, 1), (11, 1), (1231, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime11
    · exact isPrime1231
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime53 : Nat.Prime 53 := by norm_num
private theorem isPrime4877 : Nat.Prime 4877 := by
  refine Erdos396Eighteen.check_prime 4877 2 13 [(2, 2), (23, 1), (53, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime23
    · exact isPrime53
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime68279 : Nat.Prime 68279 := by
  refine Erdos396Eighteen.check_prime 68279 7 17 [(2, 1), (7, 1), (4877, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime7
    · exact isPrime4877
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

def largeW28Endpoints04 : List ℕ :=
  [2008415230, 2008415231, 2013253533, 2013253534, 2030023679, 2040528638, 2046492287, 2057305535, 2059337663, 2060384255, 2062477311, 2063466238, 2063466239, 2078227967, 2078400511, 2078932733, 2079053567, 2079586751, 2080013951, 2080157693, 2080169663, 2080354174, 2099247071, 2104358783]

theorem large_w28_excluded_04 {n W : ℕ} (wide : 28 ≤ W) (member : n ∈ largeW28Endpoints04) :
    ¬ n.descFactorial W ∣ n.centralBinom := by
  simp only [largeW28Endpoints04, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact large_prime_window_obstruction isPrime65393 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2008415230 % 65393 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime65393 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2008415231 % 65393 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime81439 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2013253533 % 81439 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime81439 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2013253534 % 81439 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime82471 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2030023679 % 82471 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime90787 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2040528638 % 90787 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime93601 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2046492287 % 93601 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime93323 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2057305535 % 93323 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime80917 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2059337663 % 80917 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime112577 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2060384255 % 112577 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime88223 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2062477311 % 88223 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime80803 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2063466238 % 80803 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime113947 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2063466239 % 113947 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime69779 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2078227967 % 69779 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime202751 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2078400511 % 202751 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime372769 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2078932733 % 372769 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime104161 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2079053567 % 104161 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime72341 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2079586751 % 72341 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime78893 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2080013951 % 78893 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime77641 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2080157693 % 77641 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime118589 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2080169663 % 118589 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime67961 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2080354174 % 67961 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime162493 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2099247071 % 162493 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime68279 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2104358783 % 68279 < 28) wide) (by decide +kernel)

end Erdos396FirstShell

#print axioms Erdos396FirstShell.large_w28_excluded_04
