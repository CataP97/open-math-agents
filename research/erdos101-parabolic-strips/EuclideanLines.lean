import LatticeCount
import FormalConjecturesForMathlib.Geometry.«2d»

/-! Coordinates for lattice points and lines in the project's Euclidean plane. -/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos101Parabolic

noncomputable def planeXY (x y : ℝ) : ℝ² := WithLp.toLp 2 ![x, y]

@[simp] theorem planeXY_x (x y : ℝ) : planeXY x y 0 = x := by simp [planeXY]

@[simp] theorem planeXY_y (x y : ℝ) : planeXY x y 1 = y := by simp [planeXY]

noncomputable def planePoint (p : ℤ × ℤ) : ℝ² := planeXY p.1 p.2

noncomputable def planeEmbedding : (ℤ × ℤ) ↪ ℝ² where
  toFun := planePoint
  inj' := by
    intro p q eq
    have hx := congrArg (fun t : ℝ² => t 0) eq
    have hy := congrArg (fun t : ℝ² => t 1) eq
    simp [planePoint] at hx hy
    exact Prod.ext hx hy

private theorem lineMap_x (p q : ℝ²) (t : ℝ) :
    AffineMap.lineMap p q t 0 = t * (q 0 - p 0) + p 0 := by
  rw [AffineMap.lineMap_apply_module']
  rfl

private theorem lineMap_y (p q : ℝ²) (t : ℝ) :
    AffineMap.lineMap p q t 1 = t * (q 1 - p 1) + p 1 := by
  rw [AffineMap.lineMap_apply_module']
  rfl

noncomputable def verticalLine (x : ℤ) : AffineSubspace ℝ ℝ² :=
  affineSpan ℝ {planeXY x 0, planeXY x 1}

noncomputable def graphLine (c : ℝ × ℝ) : AffineSubspace ℝ ℝ² :=
  affineSpan ℝ {planeXY 0 c.2, planeXY 1 (c.1+c.2)}

theorem mem_verticalLine {x : ℤ} {p : ℝ²} :
    p ∈ verticalLine x ↔ p 0 = (x : ℝ) := by
  rw [verticalLine, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp [lineMap_x]
  · intro hx
    refine ⟨p 1, ?_⟩
    ext i
    fin_cases i
    · simpa [lineMap_x] using hx.symm
    · simp [lineMap_y]

theorem mem_graphLine {c : ℝ × ℝ} {p : ℝ²} :
    p ∈ graphLine c ↔ p 1 = c.1 * p 0 + c.2 := by
  rw [graphLine, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp [lineMap_x, lineMap_y, mul_comm]
  · intro hy
    refine ⟨p 0, ?_⟩
    ext i
    fin_cases i
    · simp [lineMap_x]
    · simpa [lineMap_y, mul_comm] using hy.symm

theorem lattice_line_shape {p q : ℤ × ℤ} (different : p ≠ q) :
    let L := affineSpan ℝ {planePoint p, planePoint q}
    (∃ x, L = verticalLine x) ∨ ∃ c, L = graphLine c := by
  dsimp
  have ne : planePoint p ≠ planePoint q := fun h => different (planeEmbedding.injective h)
  by_cases column : p.1 = q.1
  · left
    refine ⟨p.1, affineSpan_pair_eq_of_mem_of_mem_of_ne ?_ ?_ ne⟩
    · change planePoint p ∈ verticalLine p.1
      simp [mem_verticalLine, planePoint]
    · change planePoint q ∈ verticalLine p.1
      simp [mem_verticalLine, planePoint, column]
  · right
    let m := ((q.2 : ℝ) - p.2) / ((q.1 : ℝ) - p.1)
    let b := (p.2 : ℝ) - m * (p.1 : ℝ)
    have gap : (q.1 : ℝ) - p.1 ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast Ne.symm column
    have hm : m * ((q.1 : ℝ) - p.1) = (q.2 : ℝ) - p.2 := div_mul_cancel₀ _ gap
    refine ⟨(m,b), affineSpan_pair_eq_of_mem_of_mem_of_ne ?_ ?_ ne⟩
    · change planePoint p ∈ graphLine (m,b)
      simp [mem_graphLine, planePoint, b]
    · change planePoint q ∈ graphLine (m,b)
      simp only [mem_graphLine, planePoint, planeXY_x, planeXY_y]
      dsimp [b]
      nlinarith only [hm]

end Erdos101Parabolic

#print axioms Erdos101Parabolic.mem_verticalLine
#print axioms Erdos101Parabolic.mem_graphLine
#print axioms Erdos101Parabolic.lattice_line_shape
