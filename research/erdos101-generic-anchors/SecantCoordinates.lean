import Mathlib

/-! Algebraic coordinates for coincidences of intersections with parabola chords. -/

namespace Erdos101ChordNormalForms

variable {K : Type*} [Field K]

/-- The ordinate of the chord through the parabola's parameters a and b.
Equal parameters give the tangent. -/
def ordinate (a b x : K) : K := (a + b) * x - a * b

/-- The multiplicative coordinate for two distinct test-line roots. -/
def splitCoordinate (α β x : K) : K := (x - α) / (x - β)

/-- The additive coordinate for a repeated test-line root. -/
def tangentCoordinate (r x : K) : K := 1 / (x - r)

theorem ordinate_comm (a b x : K) : ordinate a b x = ordinate b a x := by
  unfold ordinate
  ring

theorem ordinate_at_endpoint (a b : K) : ordinate a b a = a^2 := by
  unfold ordinate
  ring

private theorem cross_difference (α β a b x : K) :
    (x - α) * ((a - β) * (b - β)) - ((a - α) * (b - α)) * (x - β) =
      (α - β) * (ordinate a b x - ordinate α β x) := by
  unfold ordinate
  ring

/-- Away from the pole, meeting a secant is equivalent to multiplication
of the fractional coordinates of the two endpoints. -/
theorem split_intersection_iff {α β a b x : K}
    (hRoots : α ≠ β) (ha : a ≠ β) (hb : b ≠ β) (hx : x ≠ β) :
    ordinate a b x = ordinate α β x ↔
      splitCoordinate α β x = splitCoordinate α β a * splitCoordinate α β b := by
  unfold splitCoordinate
  rw [div_mul_div_comm, div_eq_div_iff (sub_ne_zero.mpr hx)
    (mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb))]
  constructor
  · intro h
    apply sub_eq_zero.mp
    rw [cross_difference, h, sub_self, mul_zero]
  · intro h
    have hZero := sub_eq_zero.mpr h
    rw [cross_difference] at hZero
    exact sub_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_left (sub_ne_zero.mpr hRoots))

theorem split_coordinate_injOn {α β : K} (hRoots : α ≠ β) :
    Set.InjOn (splitCoordinate α β) {x | x ≠ β} := by
  intro x hx y hy hEq
  change x ≠ β at hx
  change y ≠ β at hy
  have hCross := (div_eq_div_iff (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy)).mp hEq
  have hZero : (α - β) * (x - y) = 0 := by linear_combination hCross
  exact sub_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_left (sub_ne_zero.mpr hRoots))

private theorem intersection_ne_pole {α β a b x : K}
    (ha : a ≠ β) (hb : b ≠ β) (h : ordinate a b x = ordinate α β x) : x ≠ β := by
  intro hEq
  subst x
  unfold ordinate at h
  have hZero : (β - a) * (β - b) = 0 := by linear_combination -h
  exact (mul_ne_zero (sub_ne_zero.mpr ha.symm) (sub_ne_zero.mpr hb.symm)) hZero

private theorem slope_ne_of_intersection {α β a b x : K}
    (ha : a ≠ β) (hb : b ≠ β) (hMeet : ordinate a b x = ordinate α β x) :
    a + b ≠ α + β := by
  intro hSlope
  unfold ordinate at hMeet
  have hProduct : a*b = α*β := by linear_combination x*hSlope - hMeet
  have hZero : (β - a) * (β - b) = 0 := by linear_combination hProduct - β*hSlope
  exact (mul_ne_zero (sub_ne_zero.mpr ha.symm) (sub_ne_zero.mpr hb.symm)) hZero

private theorem intersection_of_distinct_slopes {α β a b : K} (hSlope : a + b ≠ α + β) :
    ∃! x, ordinate a b x = ordinate α β x := by
  have hDiff : a + b - (α + β) ≠ 0 := sub_ne_zero.mpr hSlope
  let x := (a*b - α*β) / (a + b - (α + β))
  have hx : (a + b - (α + β)) * x = a*b - α*β := by
    dsimp [x]
    rw [mul_comm, div_mul_cancel₀ _ hDiff]
  refine ⟨x, ?_, fun y hy => ?_⟩
  · unfold ordinate
    linear_combination hx
  · apply mul_left_cancel₀ hDiff
    unfold ordinate at hy
    linear_combination hy - hx

/-- Product one records the parallel case. -/
theorem split_product_eq_one_iff {α β a b : K}
    (hRoots : α ≠ β) (ha : a ≠ β) (hb : b ≠ β) :
    splitCoordinate α β a * splitCoordinate α β b = 1 ↔ a + b = α + β := by
  unfold splitCoordinate
  rw [div_mul_div_comm, div_eq_iff (mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)), one_mul]
  have hDifference :
      (a - α) * (b - α) - (a - β) * (b - β) = (β - α) * (a + b - (α + β)) := by ring
  constructor
  · intro h
    have hZero := sub_eq_zero.mpr h
    rw [hDifference] at hZero
    exact sub_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_left (sub_ne_zero.mpr hRoots.symm))
  · intro h
    apply sub_eq_zero.mp
    rw [hDifference, h, sub_self, mul_zero]

/-- A finite common intersection is exactly a collision of products
away from the parallel value one. -/
theorem split_collision_iff {α β a b c d : K}
    (hRoots : α ≠ β) (ha : a ≠ β) (hb : b ≠ β) (hc : c ≠ β) (hd : d ≠ β) :
    (∃ x, ordinate a b x = ordinate α β x ∧ ordinate c d x = ordinate α β x) ↔
      (splitCoordinate α β a * splitCoordinate α β b =
        splitCoordinate α β c * splitCoordinate α β d) ∧
        splitCoordinate α β a * splitCoordinate α β b ≠ 1 := by
  constructor
  · rintro ⟨x, hAB, hCD⟩
    have hx := intersection_ne_pole ha hb hAB
    have hLeft := (split_intersection_iff hRoots ha hb hx).mp hAB
    have hRight := (split_intersection_iff hRoots hc hd hx).mp hCD
    exact ⟨hLeft.symm.trans hRight, fun h => slope_ne_of_intersection ha hb hAB
      ((split_product_eq_one_iff hRoots ha hb).mp h)⟩
  · rintro ⟨hEq, hNonparallel⟩
    have hSlope := fun h => hNonparallel ((split_product_eq_one_iff hRoots ha hb).mpr h)
    obtain ⟨x, hx, _⟩ := intersection_of_distinct_slopes hSlope
    have hxNe := intersection_ne_pole ha hb hx
    have hValue := (split_intersection_iff hRoots ha hb hxNe).mp hx
    exact ⟨x, hx, (split_intersection_iff hRoots hc hd hxNe).mpr (hValue.trans hEq)⟩

theorem tangent_intersection_iff {r a b x : K} (ha : a ≠ r) (hb : b ≠ r) (hx : x ≠ r) :
    ordinate a b x = ordinate r r x ↔
      tangentCoordinate r x = tangentCoordinate r a + tangentCoordinate r b := by
  unfold tangentCoordinate
  rw [one_div_add_one_div (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb),
    div_eq_div_iff (sub_ne_zero.mpr hx) (mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)),
    one_mul]
  unfold ordinate
  constructor <;> intro h <;> linear_combination -h

/-- Sum zero records parallelism to the tangent. -/
theorem tangent_sum_eq_zero_iff {r a b : K} (ha : a ≠ r) (hb : b ≠ r) :
    tangentCoordinate r a + tangentCoordinate r b = 0 ↔ a + b = r + r := by
  unfold tangentCoordinate
  rw [one_div_add_one_div (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb),
    div_eq_iff (mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)),
    zero_mul]
  constructor <;> intro h <;> linear_combination h

/-- Coincidence on a tangent is a collision of nonzero reciprocal sums. -/
theorem tangent_collision_iff {r a b c d : K}
    (ha : a ≠ r) (hb : b ≠ r) (hc : c ≠ r) (hd : d ≠ r) :
    (∃ x, ordinate a b x = ordinate r r x ∧ ordinate c d x = ordinate r r x) ↔
      (tangentCoordinate r a + tangentCoordinate r b =
        tangentCoordinate r c + tangentCoordinate r d) ∧
        tangentCoordinate r a + tangentCoordinate r b ≠ 0 := by
  constructor
  · rintro ⟨x, hAB, hCD⟩
    have hx := intersection_ne_pole ha hb hAB
    have hLeft := (tangent_intersection_iff ha hb hx).mp hAB
    have hRight := (tangent_intersection_iff hc hd hx).mp hCD
    exact ⟨hLeft.symm.trans hRight, fun h => slope_ne_of_intersection ha hb hAB
      ((tangent_sum_eq_zero_iff ha hb).mp h)⟩
  · rintro ⟨hEq, hNonparallel⟩
    have hSlope := fun h => hNonparallel ((tangent_sum_eq_zero_iff ha hb).mpr h)
    obtain ⟨x, hx, _⟩ := intersection_of_distinct_slopes hSlope
    have hxNe := intersection_ne_pole ha hb hx
    have hValue := (tangent_intersection_iff ha hb hxNe).mp hx
    exact ⟨x, hx, (tangent_intersection_iff hc hd hxNe).mpr (hValue.trans hEq)⟩

theorem ordinate_at_vertical (a b u : K) :
    ordinate a b u = u^2 - (a - u) * (b - u) := by
  unfold ordinate
  ring

/-- The vertical test line uses ordinary shifted products. -/
theorem vertical_collision_iff (a b c d u : K) :
    ordinate a b u = ordinate c d u ↔ (a - u) * (b - u) = (c - u) * (d - u) := by
  rw [ordinate_at_vertical, ordinate_at_vertical, sub_right_inj]

/-- Two chords through a point off the parabola cannot share just one endpoint. -/
theorem shared_endpoint_forces_equal {a b c x : K}
    (hOff : ordinate a b x ≠ x^2) (hEq : ordinate a b x = ordinate a c x) : b = c := by
  have hx : x ≠ a := by
    intro h
    rw [h] at hOff
    exact hOff (ordinate_at_endpoint a b)
  unfold ordinate at hEq
  have hZero : (x - a) * (b - c) = 0 := by linear_combination hEq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_left (sub_ne_zero.mpr hx))

#print axioms split_collision_iff
#print axioms tangent_collision_iff
#print axioms vertical_collision_iff
#print axioms shared_endpoint_forces_equal

end Erdos101ChordNormalForms
