import ParabolaLineCollisions

/-! A real exterior test line has circle-valued chord coordinates. -/

namespace Erdos101ChordNormalForms

/-- A negative discriminant gives conjugate roots whose fractional
coordinate has unit norm at every real abscissa. -/
theorem complex_roots_of_negative_discriminant {u v : ℝ} (h : u^2 < 4*v) :
    ∃ α β : ℂ, α ≠ β ∧ α + β = (u : ℂ) ∧ α * β = (v : ℂ) ∧
      ∀ x : ℝ, (x : ℂ) ≠ α ∧ (x : ℂ) ≠ β ∧ ‖splitCoordinate α β (x : ℂ)‖ = 1 := by
  have hD : 0 < v-(u/2)^2 := by nlinarith only [h]
  let d := Real.sqrt (v-(u/2)^2)
  let α : ℂ := ⟨u/2,d⟩
  let β : ℂ := ⟨u/2,-d⟩
  have hPos : 0 < d := Real.sqrt_pos.mpr hD
  have hSq : d^2 = v-(u/2)^2 := Real.sq_sqrt hD.le
  refine ⟨α, β, ?_, ?_, ?_, fun x => ?_⟩
  · intro he
    have hIm : d = -d := congrArg Complex.im he
    linarith
  · apply Complex.ext <;> simp [α, β]
  · apply Complex.ext <;> simp [α, β, Complex.mul_re, Complex.mul_im] <;> nlinarith only [hSq]
  · have ha : (x : ℂ) ≠ α := by
      intro he
      have hIm : 0 = d := congrArg Complex.im he
      linarith
    have hb : (x : ℂ) ≠ β := by
      intro he
      have hIm : 0 = -d := congrArg Complex.im he
      linarith
    have hConj : star ((x : ℂ) - α) = (x : ℂ) - β := by
      apply Complex.ext <;> simp [α, β, Complex.sub_re, Complex.sub_im]
    have hNorm : ‖(x : ℂ) - β‖ = ‖(x : ℂ) - α‖ := by
      rw [← hConj, norm_star]
    refine ⟨ha, hb, ?_⟩
    rw [splitCoordinate, norm_div, hNorm, div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ha))]

/-- For a real exterior line, coincident chord intersections correspond
to equal unit-circle products away from the parallel value one. -/
theorem real_exterior_collision_coordinates {u v : ℝ} (h : u^2 < 4*v) :
    ∃ α β : ℂ, α ≠ β ∧ (∀ x : ℝ, ‖splitCoordinate α β (x : ℂ)‖ = 1) ∧
      ∀ a b c d : ℝ, a ≠ b → c ≠ d →
        (chordsMeetOnGraph a b c d u v ↔
          splitCoordinate α β (a : ℂ) * splitCoordinate α β (b : ℂ) =
            splitCoordinate α β (c : ℂ) * splitCoordinate α β (d : ℂ) ∧
            splitCoordinate α β (a : ℂ) * splitCoordinate α β (b : ℂ) ≠ 1) := by
  obtain ⟨α, β, hRoots, hSum, hProduct, hReal⟩ := complex_roots_of_negative_discriminant h
  refine ⟨α, β, hRoots, fun x => (hReal x).2.2, fun a b c d hab hcd => ?_⟩
  rw [chords_meet_on_graph_iff hab hcd, ← split_collision_iff hRoots
    (hReal a).2.1 (hReal b).2.1 (hReal c).2.1 (hReal d).2.1]
  constructor
  · rintro ⟨x, hAB, hCD⟩
    refine ⟨(x : ℂ), ?_, ?_⟩
    · unfold ordinate at hAB ⊢
      rw [hSum, hProduct]
      exact_mod_cast hAB
    · unfold ordinate at hCD ⊢
      rw [hSum, hProduct]
      exact_mod_cast hCD
  · rintro ⟨z, hAB, hCD⟩
    unfold ordinate at hAB hCD
    rw [hSum, hProduct] at hAB hCD
    refine ⟨z.re, ?_, ?_⟩
    · simpa [ordinate, Complex.mul_re, Complex.sub_re] using congrArg Complex.re hAB
    · simpa [ordinate, Complex.mul_re, Complex.sub_re] using congrArg Complex.re hCD

#print axioms complex_roots_of_negative_discriminant
#print axioms real_exterior_collision_coordinates

end Erdos101ChordNormalForms
