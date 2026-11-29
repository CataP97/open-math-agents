import Saturation
import Mathlib

/-! Exact, finite cofactor certificates for the saturated Erdős 396 witnesses. -/

namespace Erdos396Saturation

set_option maxRecDepth 4096

private def tailAt (p row : ℕ) : Prop :=
  row.factorization p ≤ carries p (row / p ^ row.factorization p)

private theorem prime_and_tail {p row e : ℕ} (hp : p.Prime) (hn : row ≠ 0)
    (hdvd : p ^ e ∣ row) (hnot : ¬ p ^ (e + 1) ∣ row)
    (hc : e ≤ carries p (row / p ^ e)) : p.Prime ∧ tailAt p row := by
  refine ⟨hp, ?_⟩
  unfold tailAt
  rw [factorization_eq_of_pow_dvd_of_not_dvd hp hn hdvd hnot]
  exact hc

private theorem prime_dvd_mem {p : ℕ} (hp : p.Prime) (factors : List ℕ)
    (hprime : ∀ q ∈ factors, q.Prime) (hdiv : p ∣ factors.prod) : p ∈ factors := by
  induction factors with
  | nil => exact (hp.not_dvd_one (by simpa using hdiv)).elim
  | cons q factors ih =>
    rw [List.prod_cons, hp.dvd_mul] at hdiv
    rcases hdiv with hq | hrest
    · have hq' := hprime q (by simp)
      exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq').mp hq))
    · exact List.mem_cons_of_mem _ (ih (fun r hr => hprime r (by simp [hr])) hrest)

private theorem certified_row (row headFactor : ℕ) (factors : List ℕ)
    (hprod : row = headFactor * factors.prod)
    (hcert : ∀ q ∈ factors, q.Prime ∧ tailAt q row)
    (p : ℕ) (hp : p.Prime) (hpre : headFactor < p) (hprepos : 0 < headFactor)
    (hdiv : p ∣ row) : tailAt p row := by
  rw [hprod, hp.dvd_mul] at hdiv
  rcases hdiv with hb | hrest
  · exact (not_le_of_gt hpre (Nat.le_of_dvd hprepos hb)).elim
  · exact (hcert p (prime_dvd_mem hp factors (fun q hq => (hcert q hq).1) hrest)).2

private def l5 : ℕ → ℕ
  | 2 => 4
  | 3 => 3
  | 5 => 2
  | _ => 0

private theorem row5_0 (p : ℕ) (hp : p.Prime) (hlarge : 10 < p)
    (hdvd : p ∣ 147949199 - 0) : tailAt p (147949199 - 0) := by
  apply certified_row (147949199 - 0) 1 [37, 37, 67, 1613] ?_ ?_ p hp (by omega) (by decide) hdvd
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_and_tail (p := 37) (e := 2)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    · exact prime_and_tail (p := 37) (e := 2)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    · exact prime_and_tail (p := 67) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    · exact prime_and_tail (p := 1613) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)

private theorem row5_1 (p : ℕ) (hp : p.Prime) (hlarge : 10 < p)
    (hdvd : p ∣ 147949199 - 1) : tailAt p (147949199 - 1) := by
  apply certified_row (147949199 - 1) 2 [17, 271, 16057] ?_ ?_ p hp (by omega) (by decide) hdvd
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_and_tail (p := 17) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    · exact prime_and_tail (p := 271) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    · exact prime_and_tail (p := 16057) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)

private theorem row5_2 (p : ℕ) (hp : p.Prime) (hlarge : 10 < p)
    (hdvd : p ∣ 147949199 - 2) : tailAt p (147949199 - 2) := by
  apply certified_row (147949199 - 2) 3 [11, 41, 43, 2543] ?_ ?_ p hp (by omega) (by decide) hdvd
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_and_tail (p := 11) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    · exact prime_and_tail (p := 41) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    · exact prime_and_tail (p := 43) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    · exact prime_and_tail (p := 2543) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)

private theorem row5_3 (p : ℕ) (hp : p.Prime) (hlarge : 10 < p)
    (hdvd : p ∣ 147949199 - 3) : tailAt p (147949199 - 3) := by
  apply certified_row (147949199 - 3) 4 [151, 397, 617] ?_ ?_ p hp (by omega) (by decide) hdvd
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_and_tail (p := 151) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    · exact prime_and_tail (p := 397) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    · exact prime_and_tail (p := 617) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)

private theorem row5_4 (p : ℕ) (hp : p.Prime) (hlarge : 10 < p)
    (hdvd : p ∣ 147949199 - 4) : tailAt p (147949199 - 4) := by
  apply certified_row (147949199 - 4) 5 [4643, 6373] ?_ ?_ p hp (by omega) (by decide) hdvd
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_and_tail (p := 4643) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    · exact prime_and_tail (p := 6373) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)

private theorem row5_5 (p : ℕ) (hp : p.Prime) (hlarge : 10 < p)
    (hdvd : p ∣ 147949199 - 5) : tailAt p (147949199 - 5) := by
  apply certified_row (147949199 - 5) 6 [2731, 9029] ?_ ?_ p hp (by omega) (by decide) hdvd
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_and_tail (p := 2731) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    · exact prime_and_tail (p := 9029) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)

theorem witness_5 : witness 5 147949199 := by
  have hn : 5 + 1 ≤ 147949199 := by decide
  refine ⟨hn, ?_, ?_, ?_⟩
  · apply small_of_large_powers hn l5
    intro p hp hsmall
    interval_cases p
    all_goals norm_num at hp
    all_goals decide +kernel
  · apply middle_of_saturation hn
    intro p hp hlo hhi
    interval_cases p
    all_goals norm_num at hp
    all_goals decide +kernel
  · intro p hp hlarge i hi hdvd
    interval_cases i
    · exact row5_0 p hp hlarge hdvd
    · exact row5_1 p hp hlarge hdvd
    · exact row5_2 p hp hlarge hdvd
    · exact row5_3 p hp hlarge hdvd
    · exact row5_4 p hp hlarge hdvd
    · exact row5_5 p hp hlarge hdvd

#print axioms witness_5

private def l6 : ℕ → ℕ
  | 2 => 4
  | 3 => 3
  | 5 => 2
  | 7 => 2
  | _ => 0

private theorem row6_0 (p : ℕ) (hp : p.Prime) (hlarge : 12 < p)
    (hdvd : p ∣ 833298958799 - 0) : tailAt p (833298958799 - 0) := by
  apply certified_row (833298958799 - 0) 1 [23, 827, 1063, 41213] ?_ ?_ p hp (by omega) (by decide) hdvd
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_and_tail (p := 23) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    · exact prime_and_tail (p := 827) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    · exact prime_and_tail (p := 1063) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    · exact prime_and_tail (p := 41213) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)

private theorem row6_1 (p : ℕ) (hp : p.Prime) (hlarge : 12 < p)
    (hdvd : p ∣ 833298958799 - 1) : tailAt p (833298958799 - 1) := by
  apply certified_row (833298958799 - 1) 2 [1549, 3547, 75833] ?_ ?_ p hp (by omega) (by decide) hdvd
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_and_tail (p := 1549) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    · exact prime_and_tail (p := 3547) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    · exact prime_and_tail (p := 75833) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)

private theorem row6_2 (p : ℕ) (hp : p.Prime) (hlarge : 12 < p)
    (hdvd : p ∣ 833298958799 - 2) : tailAt p (833298958799 - 2) := by
  apply certified_row (833298958799 - 2) 3 [37, 113, 271, 245149] ?_ ?_ p hp (by omega) (by decide) hdvd
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_and_tail (p := 37) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    · exact prime_and_tail (p := 113) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    · exact prime_and_tail (p := 271) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    · exact prime_and_tail (p := 245149) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)

private theorem row6_3 (p : ℕ) (hp : p.Prime) (hlarge : 12 < p)
    (hdvd : p ∣ 833298958799 - 3) : tailAt p (833298958799 - 3) := by
  apply certified_row (833298958799 - 3) 4 [385663, 540173] ?_ ?_ p hp (by omega) (by decide) hdvd
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_and_tail (p := 385663) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    · exact prime_and_tail (p := 540173) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)

private theorem row6_4 (p : ℕ) (hp : p.Prime) (hlarge : 12 < p)
    (hdvd : p ∣ 833298958799 - 4) : tailAt p (833298958799 - 4) := by
  apply certified_row (833298958799 - 4) 5 [29, 29, 773, 256363] ?_ ?_ p hp (by omega) (by decide) hdvd
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_and_tail (p := 29) (e := 2)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    · exact prime_and_tail (p := 29) (e := 2)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    · exact prime_and_tail (p := 773) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    · exact prime_and_tail (p := 256363) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)

private theorem row6_5 (p : ℕ) (hp : p.Prime) (hlarge : 12 < p)
    (hdvd : p ∣ 833298958799 - 5) : tailAt p (833298958799 - 5) := by
  apply certified_row (833298958799 - 5) 6 [31, 59, 79, 961189] ?_ ?_ p hp (by omega) (by decide) hdvd
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_and_tail (p := 31) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    · exact prime_and_tail (p := 59) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    · exact prime_and_tail (p := 79) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    · exact prime_and_tail (p := 961189) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)

private theorem row6_6 (p : ℕ) (hp : p.Prime) (hlarge : 12 < p)
    (hdvd : p ∣ 833298958799 - 6) : tailAt p (833298958799 - 6) := by
  apply certified_row (833298958799 - 6) 7 [691, 3331, 51719] ?_ ?_ p hp (by omega) (by decide) hdvd
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_and_tail (p := 691) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    · exact prime_and_tail (p := 3331) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    · exact prime_and_tail (p := 51719) (e := 1)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)

theorem witness_6 : witness 6 833298958799 := by
  have hn : 6 + 1 ≤ 833298958799 := by decide
  refine ⟨hn, ?_, ?_, ?_⟩
  · apply small_of_large_powers hn l6
    intro p hp hsmall
    interval_cases p
    all_goals norm_num at hp
    all_goals decide +kernel
  · apply middle_of_saturation hn
    intro p hp hlo hhi
    interval_cases p
    all_goals norm_num at hp
    all_goals decide +kernel
  · intro p hp hlarge i hi hdvd
    interval_cases i
    · exact row6_0 p hp hlarge hdvd
    · exact row6_1 p hp hlarge hdvd
    · exact row6_2 p hp hlarge hdvd
    · exact row6_3 p hp hlarge hdvd
    · exact row6_4 p hp hlarge hdvd
    · exact row6_5 p hp hlarge hdvd
    · exact row6_6 p hp hlarge hdvd

#print axioms witness_6

end Erdos396Saturation
