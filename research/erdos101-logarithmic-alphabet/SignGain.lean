import ComparisonExpectation
import EntropyLaws

/-! The affine sign identity gives a fixed entropy gain away from a point mass. -/

namespace Erdos101SignEntropy

open Finset Erdos101Entropy Erdos101FiniteAlphabet
open scoped Classical

theorem pair_gap_le_four {E A : Type*} [Fintype E] [Fintype A] [DecidableEq A]
    (symbol : E → Fin 4 → A)
    (inj : ∀ i j, i ≠ j → Function.Injective (fun e : E => (symbol e i,symbol e j)))
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) (total : ∑ e, p e = 1)
    {i j : Fin 4} (ij : i ≠ j) :
    entropy (push (fun e => symbol e i) p) + entropy (push (fun e => symbol e j) p) - entropy p ≤
      (∑ n, entropy (push (fun e => symbol e n) p)) - 2*entropy p := by
  let H (n : Fin 4) := entropy (push (fun e => symbol e n) p)
  let pair : Finset (Fin 4) := {i,j}
  let rest := (univ : Finset (Fin 4)) \ pair
  have rest_card : rest.card = 2 := by
    unfold rest
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [pair, ij]
  obtain ⟨k, l, kl, parts⟩ := Finset.card_eq_two.mp rest_card
  have split : (∑ n ∈ rest, H n) + (∑ n ∈ pair, H n) = ∑ n, H n :=
    Finset.sum_sdiff (Finset.subset_univ _)
  rw [parts] at split
  have agree : H k+H l+ (H i+H j) = ∑ n, H n := by
    simpa [pair, ij, kl] using split
  have complementary : entropy p ≤ H k+H l :=
    (pair_entropy _ _ (inj k l kl) p hp total).1
  change H i+H j-entropy p ≤ (∑ n,H n)-2*entropy p
  linarith only [agree, complementary]

theorem distinct_draw_weight {E : Type*} [Fintype E] [DecidableEq E]
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) (total : ∑ e, p e = 1)
    {u : ℝ} (bound : ∀ e, u ≤ 1-p e) :
    u ≤ expectation2 p (fun x y => if x=y then 0 else 1) := by
  have each (x : E) : (∑ y, p x*p y*(if x=y then 0 else 1)) = p x*(1-p x) := by
    rw [← erase_total p total x, Finset.mul_sum]
    have set_eq : (univ : Finset E).erase x = univ.filter (fun y => x ≠ y) := by
      ext y
      simp [ne_comm]
    rw [set_eq, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : x=y <;> simp [h]
  unfold expectation2
  simp_rw [each]
  calc
    u = ∑ x, p x*u := by rw [← Finset.sum_mul, total, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (bound x) (hp x)

theorem three_comparison_sum {E A : Type*} [Fintype E] [DecidableEq E]
    (p : E → ℝ) (symbol : E → Fin 4 → A) (value : A → ℝ)
    {t : Fin 4 → ℝ} (inj : Function.Injective t)
    (rows : ∀ e : E, AffineRow t (fun i => value (symbol e i)))
    (rowInj : Function.Injective (fun (e : E) i => value (symbol e i)))
    {i j k : Fin 4} (ij : t i < t j) (jk : t j < t k) :
    rowComparison p value (fun e => symbol e i) (fun e => symbol e j) +
      rowComparison p value (fun e => symbol e j) (fun e => symbol e k) -
      rowComparison p value (fun e => symbol e i) (fun e => symbol e k) =
    expectation2 p (fun x y => if x=y then 0 else 1) := by
  simp only [rowComparison, expectation2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [← mul_add, ← mul_sub, affine_comparison_identity inj ij jk (rows x) (rows y)]
  simp only [rowInj.eq_iff]

theorem far_entropy_gain {E A : Type*} [Fintype E] [Fintype A]
    [DecidableEq E] [DecidableEq A]
    (symbol : E → Fin 4 → A) (value : A → ℝ) {t : Fin 4 → ℝ}
    (timeInj : Function.Injective t)
    (rows : ∀ e : E, AffineRow t (fun i => value (symbol e i)))
    (rowInj : Function.Injective (fun (e : E) i => value (symbol e i)))
    (pairInj : ∀ i j, i ≠ j → Function.Injective (fun e : E => (symbol e i,symbol e j)))
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) (total : ∑ e, p e = 1)
    {u : ℝ} (u0 : 0 ≤ u) (spread : ∀ e, u ≤ 1-p e) :
    u^2/144 ≤ (∑ i, entropy (push (fun e => symbol e i) p)) - 2*entropy p := by
  obtain ⟨i,j,k,ij,jk⟩ := ordered_three timeInj
  let C (i j : Fin 4) := rowComparison p value (fun e => symbol e i) (fun e => symbol e j)
  let H (i : Fin 4) := entropy (push (fun e => symbol e i) p)
  let gain := (∑ i,H i)-2*entropy p
  have lower : u ≤ C i j+C j k-C i k := by
    rw [show C i j+C j k-C i k = _ from three_comparison_sum p symbol value timeInj rows rowInj ij jk]
    exact distinct_draw_weight p hp total spread
  have upper (i j : Fin 4) (ne : i ≠ j) : C i j ^ 2 ≤ 16*gain :=
    (comparison_square_le p hp total value _ _ (pairInj i j ne)).trans
      (mul_le_mul_of_nonneg_left (pair_gap_le_four symbol pairInj p hp total ne) (by norm_num))
  have ij' : i ≠ j := fun h => ij.ne (congrArg t h)
  have jk' : j ≠ k := fun h => jk.ne (congrArg t h)
  have ik' : i ≠ k := fun h => (ij.trans jk).ne (congrArg t h)
  have quad : (C i j+C j k-C i k)^2 ≤ 3*(C i j^2+C j k^2+C i k^2) := by
    nlinarith only [sq_nonneg (C i j-C j k), sq_nonneg (C i j+C i k), sq_nonneg (C j k+C i k)]
  have sq := pow_le_pow_left₀ u0 lower 2
  change u^2/144 ≤ gain
  nlinarith only [sq, quad, upper i j ij', upper j k jk', upper i k ik']

#print axioms Erdos101SignEntropy.pair_gap_le_four
#print axioms Erdos101SignEntropy.distinct_draw_weight
#print axioms Erdos101SignEntropy.three_comparison_sum
#print axioms Erdos101SignEntropy.far_entropy_gain

end Erdos101SignEntropy
