import SecantCoordinates
import PlaneLines

/-! Apply the chord coordinates to real affine lines and their points. -/

namespace Erdos101ChordNormalForms

open EuclideanGeometry Finset
open Erdos101ElevenAbscissae (planarPoint planarPoint_x planarPoint_y parabola parabola_secant_iff)

/-- Both chords pass through the same real point on y = u*x - v. -/
def chordsMeetOnGraph (a b c d u v : ℝ) : Prop :=
  ∃ p : ℝ², p ∈ line[ℝ, parabola a, parabola b] ∧ p ∈ line[ℝ, parabola c, parabola d] ∧
    p.ofLp 1 = u * p.ofLp 0 - v

theorem chords_meet_on_graph_iff {a b c d u v : ℝ} (hab : a ≠ b) (hcd : c ≠ d) :
    chordsMeetOnGraph a b c d u v ↔
      ∃ x : ℝ, ordinate a b x = u*x-v ∧ ordinate c d x = u*x-v := by
  constructor
  · rintro ⟨p, hAB, hCD, hGraph⟩
    have hFirst := (parabola_secant_iff hab p).mp hAB
    have hSecond := (parabola_secant_iff hcd p).mp hCD
    exact ⟨p.ofLp 0, hFirst.symm.trans hGraph, hSecond.symm.trans hGraph⟩
  · rintro ⟨x, hAB, hCD⟩
    let p := planarPoint x (u*x-v)
    refine ⟨p, (parabola_secant_iff hab p).mpr ?_, (parabola_secant_iff hcd p).mpr ?_, ?_⟩
    · simpa only [p, planarPoint_x, planarPoint_y, ordinate] using hAB.symm
    · simpa only [p, planarPoint_x, planarPoint_y, ordinate] using hCD.symm
    · simp only [p, planarPoint_x, planarPoint_y]

theorem real_secant_collision_iff {α β a b c d : ℝ} (hab : a ≠ b) (hcd : c ≠ d)
    (hRoots : α ≠ β) (ha : a ≠ β) (hb : b ≠ β) (hc : c ≠ β) (hd : d ≠ β) :
    chordsMeetOnGraph a b c d (α + β) (α * β) ↔
      splitCoordinate α β a * splitCoordinate α β b = splitCoordinate α β c * splitCoordinate α β d ∧
        splitCoordinate α β a * splitCoordinate α β b ≠ 1 :=
  (chords_meet_on_graph_iff hab hcd).trans (split_collision_iff hRoots ha hb hc hd)

theorem real_tangent_collision_iff {r a b c d : ℝ} (hab : a ≠ b) (hcd : c ≠ d)
    (ha : a ≠ r) (hb : b ≠ r) (hc : c ≠ r) (hd : d ≠ r) :
    chordsMeetOnGraph a b c d (r + r) (r * r) ↔
      tangentCoordinate r a + tangentCoordinate r b = tangentCoordinate r c + tangentCoordinate r d ∧
        tangentCoordinate r a + tangentCoordinate r b ≠ 0 :=
  (chords_meet_on_graph_iff hab hcd).trans (tangent_collision_iff ha hb hc hd)

theorem real_vertical_collision_iff {a b c d u : ℝ} (hab : a ≠ b) (hcd : c ≠ d) :
    (∃ p : ℝ², p ∈ line[ℝ, parabola a, parabola b] ∧
      p ∈ line[ℝ, parabola c, parabola d] ∧ p.ofLp 0 = u) ↔
      (a - u) * (b - u) = (c - u) * (d - u) := by
  rw [← vertical_collision_iff a b c d u]
  constructor
  · rintro ⟨p, hAB, hCD, hx⟩
    have hFirst := (parabola_secant_iff hab p).mp hAB
    have hSecond := (parabola_secant_iff hcd p).mp hCD
    rw [hx] at hFirst hSecond
    exact hFirst.symm.trans hSecond
  · intro h
    let p := planarPoint u (ordinate a b u)
    refine ⟨p, (parabola_secant_iff hab p).mpr ?_, (parabola_secant_iff hcd p).mpr ?_, rfl⟩
    · simp only [p, planarPoint_x, planarPoint_y, ordinate]
    · simpa only [p, planarPoint_x, planarPoint_y, ordinate] using h

/-- Distinct chords through an off-parabola point use disjoint pairs of anchors. -/
theorem real_chords_through_off_parabola_disjoint {a b c d : ℝ} {p : ℝ²}
    (hab : a ≠ b) (hcd : c ≠ d)
    (hAB : p ∈ line[ℝ, parabola a, parabola b]) (hCD : p ∈ line[ℝ, parabola c, parabola d])
    (hOff : p.ofLp 1 ≠ (p.ofLp 0)^2)
    (hDistinct : line[ℝ, parabola a, parabola b] ≠ line[ℝ, parabola c, parabola d]) :
    Disjoint ({a, b} : Finset ℝ) {c, d} := by
  apply disjoint_left.mpr
  intro x hxAB hxCD
  have orient {u v : ℝ} (hNe : u ≠ v) (hx : x ∈ ({u, v} : Finset ℝ)) :
      ∃ y, x ≠ y ∧ line[ℝ, parabola u, parabola v] = line[ℝ, parabola x, parabola y] := by
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨v, hNe, rfl⟩
    · exact ⟨u, hNe.symm, by rw [Set.pair_comm]⟩
  obtain ⟨y, hxy, hLeft⟩ := orient hab hxAB
  obtain ⟨z, hxz, hRight⟩ := orient hcd hxCD
  have hy := (parabola_secant_iff hxy p).mp (hLeft ▸ hAB)
  have hz := (parabola_secant_iff hxz p).mp (hRight ▸ hCD)
  have hyOrd : p.ofLp 1 = ordinate x y (p.ofLp 0) := hy
  have hzOrd : p.ofLp 1 = ordinate x z (p.ofLp 0) := hz
  have hyz := shared_endpoint_forces_equal (fun h => hOff (hyOrd.trans h)) (hyOrd.symm.trans hzOrd)
  exact hDistinct (hLeft.trans ((by rw [hyz] :
    line[ℝ, parabola x, parabola y] = line[ℝ, parabola x, parabola z]).trans hRight.symm))

/-- The two intersection parameters of a real graph line with positive
discriminant. -/
theorem real_roots_of_positive_discriminant {u v : ℝ} (h : 4*v < u^2) :
    ∃ α β : ℝ, α ≠ β ∧ α + β = u ∧ α * β = v := by
  have hD : 0 < (u/2)^2-v := by nlinarith only [h]
  let d := Real.sqrt ((u/2)^2-v)
  have hPos : 0 < d := Real.sqrt_pos.mpr hD
  have hSq : d^2 = (u/2)^2-v := Real.sq_sqrt hD.le
  refine ⟨u/2+d, u/2-d, ?_, by ring, ?_⟩
  · intro he
    linarith
  · nlinarith only [hSq]

#print axioms real_secant_collision_iff
#print axioms real_tangent_collision_iff
#print axioms real_vertical_collision_iff
#print axioms real_chords_through_off_parabola_disjoint
#print axioms real_roots_of_positive_discriminant

end Erdos101ChordNormalForms
