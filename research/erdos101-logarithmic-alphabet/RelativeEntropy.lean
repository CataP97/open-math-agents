import JointEntropy
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Bounds for relative entropy on a finite set and on a selected event. -/

namespace Erdos101SignEntropy

open Finset Real

noncomputable def cellGap (p q : ℝ) : ℝ := q-p-p*(log q-log p)

noncomputable def relativeEntropy {A : Type*} [Fintype A] (p q : A → ℝ) : ℝ :=
  ∑ a, cellGap (p a) (q a)

noncomputable def l1Distance {A : Type*} [Fintype A] (p q : A → ℝ) : ℝ :=
  ∑ a, |p a-q a|

theorem sqrt_gap {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (support : 0 < p → 0 < q) :
    (√p-√q)^2 ≤ cellGap p q := by
  obtain zero | pp := hp.eq_or_lt
  · rw [← zero]
    simp [cellGap, Real.sq_sqrt hq]
  have qp := support pp
  let r := √(q/p)
  have rp : 0 < r := sqrt_pos.mpr (div_pos qp pp)
  have r2 : r^2 = q/p := Real.sq_sqrt (div_nonneg hq hp)
  have logs : log q-log p = 2*log r := by
    rw [← log_div qp.ne' pp.ne', ← r2, log_pow]
    norm_num
  have product : p*r = √p*√q := by
    have join : √p*r = √q := by
      unfold r
      rw [← Real.sqrt_mul hp, ← mul_div_assoc, mul_div_cancel_left₀ _ pp.ne']
    calc
      _ = (√p)^2*r := by rw [Real.sq_sqrt hp]
      _ = √p*(√p*r) := by ring
      _ = _ := by rw [join]
  have logbound := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos rp)
    (show 0 ≤ 2*p by positivity)
  rw [cellGap, logs]
  nlinarith only [logbound, product, Real.sq_sqrt hp, Real.sq_sqrt hq]

theorem cell_nonnegative {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (support : 0 < p → 0 < q) :
    0 ≤ cellGap p q := (sq_nonneg _).trans (sqrt_gap hp hq support)

theorem cell_test_log_two {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (support : 0 < p → 0 < q) : p*log 2 - q ≤ cellGap p q := by
  by_cases qz : q = 0
  · have pz : p = 0 := le_antisymm (le_of_not_gt (fun h => (support h).ne' qz)) hp
    simp [cellGap, qz, pz]
  have score := cell_nonnegative hp (mul_nonneg (by norm_num : (0:ℝ)≤2) hq)
    (fun h => mul_pos (by norm_num) (support h))
  unfold cellGap at score ⊢
  rw [log_mul (by norm_num) qz] at score
  linarith only [score]

theorem event_test {A : Type*} [Fintype A] (p q : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) (support : ∀ a, 0 < p a → 0 < q a)
    (s : Finset A) :
    log 2 * (∑ a ∈ s, p a) - (∑ a ∈ s, q a) ≤ relativeEntropy p q := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ s, cellGap (p a) (q a) := by
      apply Finset.sum_le_sum
      intro a _
      simpa only [mul_comm (log 2) (p a)] using cell_test_log_two (hp a) (hq a) (support a)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun a _ _ => cell_nonnegative (hp a) (hq a) (support a))

theorem l1_sq_le_relative {A : Type*} [Fintype A] (p q : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) (support : ∀ a, 0 < p a → 0 < q a)
    (pt : ∑ a, p a = 1) (qt : ∑ a, q a = 1) :
    l1Distance p q ^ 2 ≤ 4 * relativeEntropy p q := by
  let f (a : A) := |√(p a)-√(q a)|
  let g (a : A) := √(p a)+√(q a)
  have point (a : A) : |p a-q a| = f a*g a := by
    unfold f g
    rw [← abs_of_nonneg (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)), ← abs_mul]
    congr 1
    nlinarith only [Real.sq_sqrt (hp a), Real.sq_sqrt (hq a)]
  have fsum : (∑ a, (f a)^2) ≤ relativeEntropy p q := by
    apply Finset.sum_le_sum
    intro a _
    simpa only [f, sq_abs] using sqrt_gap (hp a) (hq a) (support a)
  have gsum : (∑ a, (g a)^2) ≤ 4 := by
    calc
      _ ≤ ∑ a, 2*(p a+q a) := by
        apply Finset.sum_le_sum
        intro a _
        unfold g
        nlinarith only [sq_nonneg (√(p a)-√(q a)), Real.sq_sqrt (hp a), Real.sq_sqrt (hq a)]
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib, pt, qt]; norm_num
  have nonneg : 0 ≤ relativeEntropy p q :=
    (Finset.sum_nonneg fun a _ => sq_nonneg (f a)).trans fsum
  unfold l1Distance
  simp_rw [point]
  calc
    _ ≤ (∑ a, (f a)^2) * (∑ a, (g a)^2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
    _ ≤ relativeEntropy p q * 4 :=
      mul_le_mul fsum gsum (Finset.sum_nonneg fun a _ => sq_nonneg (g a)) nonneg
    _ = _ := mul_comm _ _

#print axioms Erdos101SignEntropy.sqrt_gap
#print axioms Erdos101SignEntropy.event_test
#print axioms Erdos101SignEntropy.l1_sq_le_relative

end Erdos101SignEntropy
