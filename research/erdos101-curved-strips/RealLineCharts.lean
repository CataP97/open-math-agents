import EuclideanLines

/-! Charts for arbitrary real Euclidean lines. -/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos101CurvedStrip

open Erdos101Parabolic (graphLine mem_graphLine planeXY)

private theorem lineMap_coordinate (p q : ℝ²) (t : ℝ) (i : Fin 2) :
    AffineMap.lineMap p q t i = t*(q i-p i)+p i := by
  rw [AffineMap.lineMap_apply_module']
  rfl

noncomputable def verticalAt (x : ℝ) : AffineSubspace ℝ ℝ² :=
  affineSpan ℝ {planeXY x 0, planeXY x 1}

theorem mem_verticalAt {x : ℝ} {p : ℝ²} : p∈verticalAt x ↔ p 0=x := by
  rw [verticalAt, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t,rfl⟩
    simp [lineMap_coordinate]
  · intro eq
    refine ⟨p 1, ?_⟩
    ext i
    fin_cases i
    · simpa [lineMap_coordinate] using eq.symm
    · simp [lineMap_coordinate]

theorem line_form {p q : ℝ²} (different : p≠q) :
    (∃ x, affineSpan ℝ {p,q} = verticalAt x) ∨
    ∃ c, affineSpan ℝ {p,q} = graphLine c := by
  by_cases vertical : p 0=q 0
  · left
    refine ⟨p 0, affineSpan_pair_eq_of_mem_of_mem_of_ne ?_ ?_ different⟩
    · exact (mem_verticalAt (x:=p 0)).mpr rfl
    · exact (mem_verticalAt (x:=p 0)).mpr vertical.symm
  · right
    let m := (q 1-p 1)/(q 0-p 0)
    let b := p 1-m*p 0
    have hm : m*(q 0-p 0)=q 1-p 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm vertical))
    refine ⟨(m,b), affineSpan_pair_eq_of_mem_of_mem_of_ne ?_ ?_ different⟩
    · change p∈graphLine (m,b)
      simp [mem_graphLine,b]
    · change q∈graphLine (m,b)
      simp only [mem_graphLine]
      dsimp [b]
      nlinarith only [hm]

theorem graph_abscissa_injective (c : ℝ×ℝ) :
    Set.InjOn (fun p : ℝ² => p 0) (graphLine c : Set ℝ²) := by
  intro p hp q hq eq
  have yp := mem_graphLine.mp hp
  have yq := mem_graphLine.mp hq
  ext i
  fin_cases i
  · exact eq
  · change p 1=q 1
    change p 0=q 0 at eq
    rw [yp,yq,eq]

end Erdos101CurvedStrip

#print axioms Erdos101CurvedStrip.mem_verticalAt
#print axioms Erdos101CurvedStrip.line_form
#print axioms Erdos101CurvedStrip.graph_abscissa_injective
