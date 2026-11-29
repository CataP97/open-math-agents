import Mathlib

/-! Ordered cross-color pairs in a finite family of pair-disjoint blocks. -/

namespace Erdos101ColorPairs

open Finset

variable {X I : Type*}

def colorSize (S : Finset X) (color : X → Fin 3) (i : Fin 3) : ℕ :=
  (S.filter fun x => color x = i).card

def orderedCross (S : Finset X) (color : X → Fin 3) : Finset (X × X) :=
  (S ×ˢ S).filter fun row => color row.1 ≠ color row.2

theorem color_total (S : Finset X) (color : X → Fin 3) :
    colorSize S color 0 + colorSize S color 1 + colorSize S color 2 = S.card := by
  have r := sum_card_fiberwise_eq_card_filter S (univ : Finset (Fin 3)) color
  simpa [colorSize, Fin.sum_univ_three, add_assoc] using r

theorem cross_count (S : Finset X) (color : X → Fin 3) :
    (orderedCross S color).card +
      (colorSize S color 0 ^ 2 + colorSize S color 1 ^ 2 + colorSize S color 2 ^ 2) =
    S.card ^ 2 := by
  let same := (S ×ˢ S).filter fun row => color row.1 = color row.2
  have fiber (i : Fin 3) :
      (same.filter fun row => color row.1 = i).card = colorSize S color i ^ 2 := by
    have eq : (same.filter fun row => color row.1 = i) =
        (S.filter fun x => color x = i) ×ˢ (S.filter fun x => color x = i) := by
      ext row
      simp only [same, mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, equal⟩, hi⟩
        exact ⟨⟨h1, hi⟩, ⟨h2, equal.symm.trans hi⟩⟩
      · rintro ⟨⟨h1, hi⟩, ⟨h2, hj⟩⟩
        exact ⟨⟨⟨h1, h2⟩, hi.trans hj.symm⟩, hi⟩
    rw [eq, card_product, colorSize, pow_two]
  have count : colorSize S color 0 ^ 2 + colorSize S color 1 ^ 2 + colorSize S color 2 ^ 2 =
      same.card := by
    have h := sum_card_fiberwise_eq_card_filter same (univ : Finset (Fin 3)) (fun row => color row.1)
    simpa [fiber, Fin.sum_univ_three, add_assoc] using h
  rw [count]
  simpa [orderedCross, same, card_product, pow_two] using
    card_filter_add_card_filter_not (s := S ×ˢ S) (fun row => color row.1 ≠ color row.2)

/-- A four-point block containing all three colors spends ten ordered pairs. -/
theorem four_point_cross (Q : Finset X) (color : X → Fin 3) (size : Q.card = 4)
    (each : ∀ i : Fin 3, ∃ x ∈ Q, color x = i) : (orderedCross Q color).card = 10 := by
  have hp (i : Fin 3) : 0 < colorSize Q color i := by
    obtain ⟨x, hx, hi⟩ := each i
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hi⟩⟩
  have total := color_total Q color
  have h := cross_count Q color
  rw [size] at total h
  have choices :
      (colorSize Q color 0 = 2 ∧ colorSize Q color 1 = 1 ∧ colorSize Q color 2 = 1) ∨
      (colorSize Q color 0 = 1 ∧ colorSize Q color 1 = 2 ∧ colorSize Q color 2 = 1) ∨
      (colorSize Q color 0 = 1 ∧ colorSize Q color 1 = 1 ∧ colorSize Q color 2 = 2) := by
    have a := hp 0
    have b := hp 1
    have c := hp 2
    omega
  rcases choices with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  all_goals
    rw [a,b,c] at h
    omega

/-- Distinct blocks spend disjoint sets of cross-color pairs. -/
theorem block_pair_budget [DecidableEq X] (S : Finset X) (color : X → Fin 3)
    (T : Finset I) (block : I → Finset X)
    (sub : ∀ i ∈ T, block i ⊆ S)
    (four : ∀ i ∈ T, (block i).card = 4)
    (colors : ∀ i ∈ T, ∀ j : Fin 3, ∃ x ∈ block i, color x = j)
    (unique : ∀ i ∈ T, ∀ j ∈ T, ∀ x y : X, x ≠ y →
      x ∈ block i → y ∈ block i → x ∈ block j → y ∈ block j → i=j) :
    10*T.card + (colorSize S color 0 ^ 2 + colorSize S color 1 ^ 2 + colorSize S color 2 ^ 2)
      ≤ S.card ^ 2 := by
  let localPairs (i : I) := orderedCross (block i) color
  have dis : (T : Set I).PairwiseDisjoint localPairs := by
    intro i hi j hj different
    apply disjoint_left.mpr
    intro row h1 h2
    obtain ⟨m1, ne⟩ := mem_filter.mp h1
    obtain ⟨xi, yi⟩ := mem_product.mp m1
    obtain ⟨xj, yj⟩ := mem_product.mp (mem_filter.mp h2).1
    exact different (unique i hi j hj row.1 row.2 (fun eq => ne (congrArg color eq)) xi yi xj yj)
  have contained : T.biUnion localPairs ⊆ orderedCross S color := by
    intro row hr
    obtain ⟨i, hi, hrow⟩ := mem_biUnion.mp hr
    obtain ⟨m, ne⟩ := mem_filter.mp hrow
    obtain ⟨x, y⟩ := mem_product.mp m
    exact mem_filter.mpr ⟨mem_product.mpr ⟨sub i hi x, sub i hi y⟩, ne⟩
  have counted : (T.biUnion localPairs).card = 10*T.card := by
    rw [card_biUnion dis]
    calc
      _ = ∑ _i ∈ T, 10 := sum_congr rfl fun i hi => four_point_cross _ _ (four i hi) (colors i hi)
      _ = _ := by simp [Nat.mul_comm]
  have all := card_le_card contained
  rw [counted] at all
  rw [← cross_count S color]
  exact Nat.add_le_add_right all _

/-- The quadratic density deficit controls pairwise color-size imbalance. -/
theorem imbalance_bound {S : Finset X} {color : X → Fin 3} {t : ℕ}
    (budget : 10*t + (colorSize S color 0 ^ 2 + colorSize S color 1 ^ 2 + colorSize S color 2 ^ 2)
      ≤ S.card ^ 2) :
    30*(t : ℝ) + ((colorSize S color 0 : ℝ)-colorSize S color 1)^2 +
      ((colorSize S color 1 : ℝ)-colorSize S color 2)^2 +
      ((colorSize S color 2 : ℝ)-colorSize S color 0)^2 ≤ 2*(S.card : ℝ)^2 := by
  let a : ℝ := colorSize S color 0
  let b : ℝ := colorSize S color 1
  let c : ℝ := colorSize S color 2
  let n : ℝ := S.card
  have total : a+b+c = n := by
    dsimp [a,b,c,n]
    exact_mod_cast color_total S color
  have budget' : 10*(t : ℝ)+(a^2+b^2+c^2) ≤ n^2 := by
    dsimp [a,b,c,n]
    exact_mod_cast budget
  have balance : (a-b)^2+(b-c)^2+(c-a)^2 = 3*(a^2+b^2+c^2)-n^2 := by
    rw [← total]
    ring
  change 30*(t : ℝ)+(a-b)^2+(b-c)^2+(c-a)^2 ≤ 2*n^2
  linarith only [budget', balance]

theorem near_ceiling {S : Finset X} {color : X → Fin 3} {t : ℕ} {ε : ℝ}
    (budget : 10*t + (colorSize S color 0 ^ 2 + colorSize S color 1 ^ 2 + colorSize S color 2 ^ 2)
      ≤ S.card ^ 2)
    (near : ((1/15 : ℝ)-ε)*(S.card : ℝ)^2 ≤ t) :
    ((colorSize S color 0 : ℝ)-colorSize S color 1)^2 +
      ((colorSize S color 1 : ℝ)-colorSize S color 2)^2 +
      ((colorSize S color 2 : ℝ)-colorSize S color 0)^2 ≤ 30*ε*(S.card : ℝ)^2 := by
  nlinarith only [imbalance_bound budget, near]

theorem ceiling_multiple {n t : ℕ} (at_ceiling : 15*t = n^2) : 15 ∣ n := by
  have full : 15 ∣ n^2 := ⟨t, at_ceiling.symm⟩
  have p3 : 3 ∣ n*n := by simpa only [pow_two] using (show 3 ∣ 15 by decide).trans full
  have p5 : 5 ∣ n*n := by simpa only [pow_two] using (show 5 ∣ 15 by decide).trans full
  have h3 : 3 ∣ n := (Nat.prime_three.dvd_mul.mp p3).elim id id
  have h5 : 5 ∣ n := ((show Nat.Prime 5 by decide).dvd_mul.mp p5).elim id id
  exact (show (3 : ℕ).Coprime 5 by decide).mul_dvd_of_dvd_of_dvd h3 h5

end Erdos101ColorPairs

#print axioms Erdos101ColorPairs.block_pair_budget
#print axioms Erdos101ColorPairs.imbalance_bound
#print axioms Erdos101ColorPairs.near_ceiling
#print axioms Erdos101ColorPairs.ceiling_multiple
