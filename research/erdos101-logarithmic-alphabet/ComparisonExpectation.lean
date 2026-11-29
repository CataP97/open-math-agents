import CompareRows
import PairLaw

/-! Two comparisons drawn from an independent pair have mean zero. -/

namespace Erdos101SignEntropy

open Finset Erdos101Entropy Erdos101FiniteAlphabet

noncomputable def expectation2 {A : Type*} [Fintype A] (p : A → ℝ) (f : A → A → ℝ) : ℝ :=
  ∑ x, ∑ y, p x * p y * f x y

theorem expectation2_push {E A : Type*} [Fintype E] [Fintype A] [DecidableEq A]
    (p : E → ℝ) (s : E → A) (f : A → A → ℝ) :
    expectation2 (push s p) f = expectation2 p (fun x y => f (s x) (s y)) := by
  calc
    _ = ∑ x, push s p x * (∑ y, push s p y * f x y) := by
      simp only [expectation2, Finset.mul_sum, mul_assoc]
    _ = ∑ x, p x * (∑ y, push s p y * f (s x) y) :=
      push_weight s p (fun a => ∑ b, push s p b * f a b)
    _ = ∑ x, p x * (∑ y, p y * f (s x) (s y)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [push_weight s p (f (s x))]
    _ = _ := by simp only [expectation2, Finset.mul_sum, mul_assoc]

theorem expectation2_distance {A : Type*} [Fintype A] (p q : A → ℝ) (f : A → A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (pt : ∑ a, p a = 1) (qt : ∑ a, q a = 1)
    (bound : ∀ x y, |f x y| ≤ 1) :
    |expectation2 p f - expectation2 q f| ≤ 2*l1Distance p q := by
  let D (x y : A) := (p x*p y-q x*q y)*f x y
  have expand : expectation2 p f - expectation2 q f = ∑ x, ∑ y, D x y := by
    simp only [expectation2, D, sub_mul, Finset.sum_sub_distrib]
  have point (x y : A) : |D x y| ≤ |p x-q x| * p y + q x * |p y-q y| := by
    calc
      _ ≤ |p x*p y-q x*q y| := by
        unfold D
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (bound x y)
      _ = |(p x-q x)*p y+q x*(p y-q y)| := by congr 1; ring
      _ ≤ _ := by
        have h := abs_add_le ((p x-q x)*p y) (q x*(p y-q y))
        simpa only [abs_mul, abs_of_nonneg (hp y), abs_of_nonneg (hq x)] using h
  have inner (x : A) :
      (∑ y, (|p x-q x| * p y + q x * |p y-q y|)) =
        |p x-q x| + q x * l1Distance p q := by
    unfold l1Distance
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, pt, mul_one]
  rw [expand]
  calc
    _ ≤ ∑ x, |∑ y, D x y| :=
      Finset.abs_sum_le_sum_abs (fun x => ∑ y, D x y) Finset.univ
    _ ≤ ∑ x, ∑ y, |D x y| :=
      Finset.sum_le_sum (fun x _ => Finset.abs_sum_le_sum_abs (D x) Finset.univ)
    _ ≤ ∑ x, ∑ y, (|p x-q x| * p y + q x * |p y-q y|) :=
      Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => point x y))
    _ = _ := by
      simp_rw [inner]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, qt, one_mul]
      unfold l1Distance
      ring

private theorem single_sign_zero {A : Type*} [Fintype A] (p : A → ℝ) (v : A → ℝ) :
    expectation2 p (fun x y => cmpSign (v x-v y)) = 0 := by
  let F (x y : A) := p x*p y*cmpSign (v x-v y)
  have antisym (x y : A) : F y x = -F x y := by
    unfold F
    rw [show v y-v x = -(v x-v y) by ring, cmp_negate]
    ring
  have cancel : (∑ x, ∑ y, F x y) = -(∑ x, ∑ y, F x y) := by
    calc
      _ = ∑ x, ∑ y, F y x := Finset.sum_comm
      _ = ∑ x, ∑ y, -F x y := Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => antisym x y
      _ = _ := by simp only [Finset.sum_neg_distrib]
  change (∑ x, ∑ y, F x y) = 0
  linarith only [cancel]

noncomputable def comparisonKernel {A : Type*} (v : A → ℝ) (x y : A × A) : ℝ :=
  cmpSign (v x.1-v y.1) * cmpSign (v x.2-v y.2)

theorem comparisonKernel_bound {A : Type*} (v : A → ℝ) (x y : A × A) :
    |comparisonKernel v x y| ≤ 1 := by
  unfold comparisonKernel
  rw [abs_mul]
  exact mul_le_one₀ (cmp_abs _) (abs_nonneg _) (cmp_abs _)

theorem product_comparison_zero {A : Type*} [Fintype A] (l r : A → ℝ) (v : A → ℝ) :
    expectation2 (fun x : A × A => l x.1*r x.2) (comparisonKernel v) = 0 := by
  let U (x y : A) := l x*l y*cmpSign (v x-v y)
  let V (x y : A) := r x*r y*cmpSign (v x-v y)
  have left : (∑ x, ∑ y, U x y) = 0 := single_sign_zero l v
  have right : (∑ x, ∑ y, V x y) = 0 := single_sign_zero r v
  calc
    _ = ∑ a, ∑ b, ∑ c, ∑ d, U a c * V b d := by
      unfold expectation2
      simp only [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro d _
      simp only [U, V, comparisonKernel]
      ring
    _ = ∑ a, ∑ c, ∑ b, ∑ d, U a c * V b d := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = (∑ a, ∑ c, U a c) * (∑ b, ∑ d, V b d) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by simp only [Finset.mul_sum]
    _ = _ := by rw [left, right, zero_mul]

noncomputable def rowComparison {E A : Type*} [Fintype E] (p : E → ℝ)
    (v : A → ℝ) (f g : E → A) : ℝ :=
  expectation2 p (fun x y =>
    cmpSign (v (f x)-v (f y)) * cmpSign (v (g x)-v (g y)))

theorem comparison_square_le {E A : Type*} [Fintype E] [Fintype A] [DecidableEq A]
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) (total : ∑ e, p e = 1)
    (v : A → ℝ) (f g : E → A) (injective : Function.Injective (fun e => (f e,g e))) :
    rowComparison p v f g ^ 2 ≤ 16*(entropy (push f p)+entropy (push g p)-entropy p) := by
  let j := jointPair f g p
  let q := independentPair f g p
  have jp := jointPair_nonneg f g p hp
  have qp := independentPair_nonneg f g p hp
  have jt := jointPair_total f g p total
  have qt := independentPair_total f g p total
  have dist := expectation2_distance j q (comparisonKernel v) jp qp jt qt
    (comparisonKernel_bound v)
  have qzero : expectation2 q (comparisonKernel v) = 0 :=
    product_comparison_zero (push f p) (push g p) v
  have jvalue : expectation2 j (comparisonKernel v) = rowComparison p v f g :=
    expectation2_push p (fun e => (f e,g e)) (comparisonKernel v)
  rw [qzero, jvalue, sub_zero] at dist
  have sq := pow_le_pow_left₀ (abs_nonneg _) dist 2
  rw [sq_abs] at sq
  have l1 := l1_sq_le_relative j q jp qp (pair_support f g p hp) jt qt
  rw [show relativeEntropy j q = _ from pair_relative_eq_gap f g injective p hp total] at l1
  nlinarith only [sq, l1]

#print axioms Erdos101SignEntropy.expectation2_push
#print axioms Erdos101SignEntropy.expectation2_distance
#print axioms Erdos101SignEntropy.product_comparison_zero
#print axioms Erdos101SignEntropy.comparison_square_le

end Erdos101SignEntropy
