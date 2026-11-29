import EntropyLaws
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The power lost by splitting into fibers pays for the crossing tuples. -/
namespace Erdos101FiniteAlphabet

open Finset Real

private theorem probability_power_gap {A : Type*} [Fintype A] (p : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (total : ∑ a, p a = 1) (maximum : A)
    (maximal : ∀ a, p a ≤ p maximum) {α : ℝ} (α1 : 1 ≤ α) (α2 : α ≤ 2) :
    (α - 1) * (1 - p maximum) ≤ 1 - ∑ a, (p a)^α := by
  have term (a : A) : (p a)^α ≤ p a * (p maximum)^(α-1) := by
    calc
      _ = (p a)^(1+(α-1)) := by rw [show 1+(α-1)=α by ring]
      _ = p a * (p a)^(α-1) := by
        rw [rpow_add_of_nonneg (hp a) zero_le_one (sub_nonneg.mpr α1), rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow (hp a) (maximal a) (by linarith)) (hp a)
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun a _ => term a)
  rw [← Finset.sum_mul, total, one_mul] at sum
  have line := rpow_one_add_le_one_add_mul_self
    (s := p maximum - 1) (by linarith only [hp maximum])
    (sub_nonneg.mpr α1) (by linarith only [α2])
  rw [show 1+(p maximum-1)=p maximum by ring] at line
  nlinarith only [sum,line]

private theorem three_small_factors {A : Type*} [Fintype A]
    (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (total : ∑ a, p a = 1) (maximum : A)
    (choice : Fin 4 → A) (inj : Function.Injective choice)
    {s : ℝ} (smin : (1/3 : ℝ) ≤ s) :
    (∏ i, (p (choice i))^s) ≤ 1-p maximum := by
  classical
  let u := 1-p maximum
  have up : 0 ≤ u := sub_nonneg.mpr (law_at_most_one p hp total maximum)
  have uone : u ≤ 1 := by dsimp [u]; linarith only [hp maximum]
  obtain ⟨pivot, outside⟩ : ∃ j : Fin 4, ∀ i, i ≠ j → choice i ≠ maximum := by
    by_cases hit : ∃ i, choice i = maximum
    · obtain ⟨j, eq⟩ := hit
      exact ⟨j,fun i ij h => ij (inj (h.trans eq.symm))⟩
    · exact ⟨0,fun i _ h => hit ⟨i,h⟩⟩
  have near {a : A} (apart : a ≠ maximum) : p a ≤ u := by
    have member := Finset.mem_erase.mpr ⟨apart,Finset.mem_univ a⟩
    have le := Finset.single_le_sum (fun a _ => hp a) member
    rwa [erase_total p total maximum] at le
  let cap (i : Fin 4) := if i = pivot then 1 else u^s
  have bound (i : Fin 4) : (p (choice i))^s ≤ cap i := by
    by_cases here : i = pivot
    · rw [show cap i = 1 by simp [cap,here], ← one_rpow s]
      exact rpow_le_rpow (hp _) (law_at_most_one p hp total _) (by linarith)
    · rw [show cap i = u^s by simp [cap,here]]
      exact rpow_le_rpow (hp _) (near (outside i here)) (by linarith)
  have product := Finset.prod_le_prod (s := Finset.univ)
    (fun i _ => rpow_nonneg (hp (choice i)) _) (fun i _ => bound i)
  have cap_formula : (∏ i, cap i) = (u^s)^3 := by
    let tail := (Finset.univ : Finset (Fin 4)).erase pivot
    have caps : (∏ i ∈ tail, cap i) = ∏ _i ∈ tail, u^s := by
      apply Finset.prod_congr rfl
      intro i hi
      have apart := (Finset.mem_erase.mp hi).1
      simp [cap,apart]
    have head : cap pivot = 1 := by simp [cap]
    have split := Finset.prod_erase_mul Finset.univ cap (Finset.mem_univ pivot)
    calc
      _ = (∏ i ∈ tail, cap i) * cap pivot := split.symm
      _ = (u^s)^3 := by rw [caps, head, mul_one, Finset.prod_const]
                        simp [tail, Finset.card_erase_of_mem]
  change (∏ i, (p (choice i))^s) ≤ u
  calc
    _ ≤ ∏ i, cap i := product
    _ = u^(s*3) := by
      rw [cap_formula]
      simpa using (rpow_mul_natCast up s 3).symm
    _ ≤ u^(1:ℝ) := rpow_le_rpow_of_exponent_ge' up uone (by norm_num) (by linarith)
    _ = u := rpow_one _

theorem normalized_fiber_balance {A : Type*} [Fintype A]
    (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (total : ∑ a, p a = 1)
    (maximum : A) (maximal : ∀ a, p a ≤ p maximum)
    (shapes : Finset (Fin 4 → A)) (injective : ∀ f ∈ shapes, Function.Injective f)
    {s K : ℝ} (smin : (1/3 : ℝ) ≤ s) (smax : s ≤ 1/2) (Kn : 0 ≤ K)
    (size : (shapes.card : ℝ) ≤ K * (4*s-1)) :
    K * (∑ a, (p a)^(4*s)) + (∑ f ∈ shapes, ∏ i, (p (f i))^s) ≤ K := by
  let u := 1-p maximum
  have up : 0 ≤ u := sub_nonneg.mpr (law_at_most_one p hp total maximum)
  have gap := probability_power_gap p hp total maximum maximal (α:=4*s)
    (by linarith) (by linarith)
  have crosses := Finset.sum_le_sum (s := shapes) (fun f hf =>
    three_small_factors p hp total maximum f (injective f hf) smin)
  simp only [Finset.sum_const, nsmul_eq_mul] at crosses
  have price := mul_le_mul_of_nonneg_right size up
  have allowance := mul_le_mul_of_nonneg_left gap Kn
  change (∑ f ∈ shapes, ∏ i, (p (f i))^s) ≤ (shapes.card : ℝ)*u at crosses
  change K*((4*s-1)*u) ≤ K*(1-∑ a, (p a)^(4*s)) at allowance
  nlinarith only [crosses,price,allowance]

theorem fiber_balance {A : Type*} [Fintype A]
    (w : A → ℝ) (wn : ∀ a, 0 ≤ w a) (positive : 0 < ∑ a, w a)
    (shapes : Finset (Fin 4 → A)) (injective : ∀ f ∈ shapes, Function.Injective f)
    {s K : ℝ} (smin : (1/3 : ℝ) ≤ s) (smax : s ≤ 1/2) (Kn : 0 ≤ K)
    (size : (shapes.card : ℝ) ≤ K * (4*s-1)) :
    K * (∑ a, (w a)^(4*s)) + (∑ f ∈ shapes, ∏ i, (w (f i))^s) ≤
      K * (∑ a, w a)^(4*s) := by
  classical
  let N := ∑ a, w a
  let p (a : A) := w a / N
  have pn (a : A) : 0 ≤ p a := div_nonneg (wn a) positive.le
  have total : ∑ a, p a = 1 := by
    dsimp [p]
    rw [← Finset.sum_div]
    exact div_self positive.ne'
  have nonempty : (Finset.univ : Finset A).Nonempty := by
    by_contra empty
    rw [Finset.not_nonempty_iff_eq_empty.mp empty, Finset.sum_empty] at positive
    exact (lt_irrefl _) positive
  obtain ⟨m,hm,largest⟩ := Finset.exists_max_image Finset.univ p nonempty
  have measure := normalized_fiber_balance p pn total m
    (fun a => largest a (Finset.mem_univ _)) shapes injective smin smax Kn size
  have factor (a : A) (γ : ℝ) : (w a)^γ = N^γ * (p a)^γ := by
    have back : w a = N*p a := by
      dsimp [p]
      rw [mul_div_left_comm, div_self positive.ne', mul_one]
    conv_lhs => rw [back]
    exact Real.mul_rpow positive.le (pn a)
  have scale_total : (∑ a, (w a)^(4*s)) = N^(4*s)*(∑ a, (p a)^(4*s)) := by
    simp_rw [factor, Finset.mul_sum]
  have scale_shape (f : Fin 4 → A) : (∏ i, (w (f i))^s) =
      N^(4*s) * (∏ i, (p (f i))^s) := by
    have h : (N^s)^4 = N^(4*s) := by
      simpa [mul_comm] using (Real.rpow_mul_natCast positive.le s 4).symm
    simp_rw [factor]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, h]
  have scale_cross : (∑ f ∈ shapes, ∏ i, (w (f i))^s) =
      N^(4*s) * (∑ f ∈ shapes, ∏ i, (p (f i))^s) := by
    simp_rw [scale_shape, Finset.mul_sum]
  rw [scale_total,scale_cross]
  have multiplied := mul_le_mul_of_nonneg_left measure (rpow_nonneg positive.le (4*s))
  change _ ≤ K*N^(4*s)
  nlinarith only [multiplied]

end Erdos101FiniteAlphabet

#print axioms Erdos101FiniteAlphabet.normalized_fiber_balance
#print axioms Erdos101FiniteAlphabet.fiber_balance
