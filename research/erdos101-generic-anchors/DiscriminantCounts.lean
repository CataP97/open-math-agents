import PlaneLines

/-! Counting four-point lines grouped by their discriminant for the parabola. -/

namespace Erdos101ChordNormalForms

open EuclideanGeometry Finset

private theorem count_rich_parameters {X Y : Type*} {T : Finset X} {R : Finset Y}
    (inc : X → Y → Prop) [∀ x y, Decidable (inc x y)] {cap : ℕ}
    (hRich : ∀ r ∈ R, 4 ≤ (T.filter fun p => inc p r).card)
    (hCap : ∀ p ∈ T, (R.filter (inc p)).card ≤ cap) :
    4 * R.card ≤ cap * T.card := by
  have hCount :
      (∑ r ∈ R, (T.filter fun p => inc p r).card) =
        ∑ p ∈ T, (R.filter (inc p)).card := by
    simp only [card_eq_sum_ones, sum_filter]
    exact sum_comm
  calc
    _ = ∑ r ∈ R, (4 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ r ∈ R, (T.filter fun p => inc p r).card := sum_le_sum hRich
    _ = ∑ p ∈ T, (R.filter (inc p)).card := hCount
    _ ≤ ∑ p ∈ T, cap := sum_le_sum hCap
    _ = _ := by simp [Nat.mul_comm]

/-- The nonvertical line with slope 2r and discriminant 4d. -/
def discriminantLineOrdinate (r d x : ℝ) : ℝ := (r + r) * x - (r*r-d)

theorem discriminant_line_parameters_injective :
    Function.Injective (fun q : ℝ × ℝ => discriminantLineOrdinate q.1 q.2) := by
  intro a b he
  have hZero := congrFun he 0
  have hOne := congrFun he 1
  simp only [discriminantLineOrdinate, mul_zero, zero_sub] at hZero
  simp only [discriminantLineOrdinate, mul_one] at hOne
  have hFirst : a.1 = b.1 := by linarith only [hZero, hOne]
  have hSecond : a.2 = b.2 := by
    rw [hFirst] at hZero
    linarith only [hZero]
  exact Prod.ext hFirst hSecond

private theorem point_on_at_most_two_fixed_discriminant_lines (p : ℝ²) (R : Finset ℝ) (d : ℝ) :
    (R.filter (fun r => p.ofLp 1 = discriminantLineOrdinate r d (p.ofLp 0))).card ≤ 2 := by
  let S := R.filter (fun r => p.ofLp 1 = discriminantLineOrdinate r d (p.ofLp 0))
  by_cases hSmall : S.card ≤ 1
  · exact hSmall.trans (by decide)
  obtain ⟨a, b, ha, hb, hNe⟩ := one_lt_card_iff.mp (lt_of_not_ge hSmall)
  have hRelations {r s : ℝ} (hr : r ∈ S) (hs : s ∈ S) (hne : r ≠ s) :
      r+s = p.ofLp 0 + p.ofLp 0 := by
    have hR := (mem_filter.mp hr).2
    have hS := (mem_filter.mp hs).2
    unfold discriminantLineOrdinate at hR hS
    have hMul : (r-s)*(r+s-(p.ofLp 0+p.ofLp 0)) = 0 := by linear_combination hR-hS
    exact sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_left (sub_ne_zero.mpr hne))
  have hAB := hRelations ha hb hNe
  have hSub : S ⊆ {a, b} := by
    intro r hr
    by_cases he : r = a
    · simp [he]
    · have hR := hRelations ha hr (fun h => he h.symm)
      have hbEq : r = b := by linarith only [hAB,hR]
      simp [hbEq]
  exact (card_le_card hSub).trans card_le_two

/-- Every point meets at most two lines of a fixed discriminant.
Thus the number of four-rich lines in that family is at most half
the number of points. -/
theorem four_rich_fixed_discriminant (T : Finset ℝ²) (R : Finset ℝ) (d : ℝ)
    (hRich : ∀ r ∈ R, 4 ≤ (T.filter fun p =>
      p.ofLp 1 = discriminantLineOrdinate r d (p.ofLp 0)).card) :
    2 * R.card ≤ T.card := by
  have hCount := count_rich_parameters
    (fun p : ℝ² => fun r : ℝ => p.ofLp 1 = discriminantLineOrdinate r d (p.ofLp 0))
    hRich (fun p _ => point_on_at_most_two_fixed_discriminant_lines p R d)
  omega

theorem four_rich_vertical_count (T : Finset ℝ²) (R : Finset ℝ)
    (hRich : ∀ r ∈ R, 4 ≤ (T.filter fun p => p.ofLp 0 = r).card) :
    4 * R.card ≤ T.card := by
  have hRow (p : ℝ²) : (R.filter (fun r => p.ofLp 0 = r)).card ≤ 1 := by
    have hSub : R.filter (fun r => p.ofLp 0 = r) ⊆ {p.ofLp 0} :=
      fun r hr => mem_singleton.mpr (mem_filter.mp hr).2.symm
    simpa only [card_singleton] using card_le_card hSub
  simpa using count_rich_parameters (fun p : ℝ² => fun r : ℝ => p.ofLp 0 = r)
    hRich (fun p _ => hRow p)

/-- In a nonvertical four-rich family, twice the number of lines
is at most the number of distinct discriminants times the point count. -/
theorem four_rich_count_by_discriminants (T : Finset ℝ²) (L : Finset (ℝ × ℝ))
    (hRich : ∀ q ∈ L, 4 ≤ (T.filter fun p =>
      p.ofLp 1 = discriminantLineOrdinate q.1 q.2 (p.ofLp 0)).card) :
    2 * L.card ≤ (L.image Prod.snd).card * T.card := by
  have hPer (d : ℝ) : 2 * (L.filter fun q => q.2 = d).card ≤ T.card := by
    let F := L.filter fun q => q.2 = d
    let R := F.image Prod.fst
    have hR : ∀ r ∈ R, 4 ≤ (T.filter fun p =>
        p.ofLp 1 = discriminantLineOrdinate r d (p.ofLp 0)).card := by
      intro r hr
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hr
      obtain ⟨hMem, hD⟩ := mem_filter.mp hq
      simpa only [hD] using hRich q hMem
    have hInj : Set.InjOn Prod.fst (F : Set (ℝ × ℝ)) := by
      intro a ha b hb he
      exact Prod.ext he ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    have hCard : R.card = F.card := card_image_of_injOn hInj
    have hBound := four_rich_fixed_discriminant T R d hR
    rwa [hCard] at hBound
  calc
    _ = ∑ d ∈ L.image Prod.snd, 2 * (L.filter fun q => q.2 = d).card := by
      rw [← mul_sum, ← card_eq_sum_card_image Prod.snd L]
    _ ≤ ∑ d ∈ L.image Prod.snd, T.card := sum_le_sum (fun d _ => hPer d)
    _ = _ := by simp

/-- A quadratically large nonvertical four-rich family needs linearly
many distinct discriminants relative to any fixed parabola coordinates. -/
theorem discriminant_count_of_many_four_rich (T : Finset ℝ²) (L : Finset (ℝ × ℝ))
    (s : ℕ) (hT : 0 < T.card)
    (hRich : ∀ q ∈ L, 4 ≤ (T.filter fun p =>
      p.ofLp 1 = discriminantLineOrdinate q.1 q.2 (p.ofLp 0)).card)
    (hMany : T.card^2 ≤ s*L.card) :
    2*T.card ≤ s*(L.image Prod.snd).card := by
  have hBound := four_rich_count_by_discriminants T L hRich
  have hMul : T.card * (2*T.card) ≤ T.card * (s*(L.image Prod.snd).card) := calc
    _ = 2*T.card^2 := by ring
    _ ≤ 2*(s*L.card) := Nat.mul_le_mul_left 2 hMany
    _ = s*(2*L.card) := by ring
    _ ≤ s*((L.image Prod.snd).card*T.card) := Nat.mul_le_mul_left s hBound
    _ = _ := by ring
  exact le_of_mul_le_mul_left hMul hT

#print axioms four_rich_fixed_discriminant
#print axioms four_rich_vertical_count
#print axioms four_rich_count_by_discriminants
#print axioms discriminant_count_of_many_four_rich

end Erdos101ChordNormalForms
