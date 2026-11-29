import EllipsePolynomial
import PairBudget

/-! Parameterize every mark of a lattice line by an integer using Bézout. -/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos101IntegralEllipses

open Finset
open Erdos101Parabolic (planePoint planeXY planeEmbedding planeXY_x planeXY_y)

theorem primitive_segment {z w : IntPoint} (different : z ≠ w) :
    ∃ d : IntPoint, ∃ g m n : ℤ, 0 < g ∧ latticeRun z d g=w ∧ m*d.1+n*d.2=1 := by
  let x := w.1-z.1
  let y := w.2-z.2
  let g : ℤ := Int.gcd x y
  have positive : 0 < g := by
    have h0 : Int.gcd x y ≠ 0 := by
      intro zero
      obtain ⟨hx,hy⟩ := Int.gcd_eq_zero_iff.mp zero
      exact different (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp hy).symm)
    change (0:ℤ) < (Int.gcd x y : ℤ)
    exact_mod_cast (Nat.pos_of_ne_zero h0)
  obtain ⟨i,hi⟩ := Int.gcd_dvd_left x y
  obtain ⟨j,hj⟩ := Int.gcd_dvd_right x y
  change x=g*i at hi
  change y=g*j at hj
  let m := Int.gcdA x y
  let n := Int.gcdB x y
  have bez : g=x*m+y*n := Int.gcd_eq_gcd_ab x y
  rw [hi,hj] at bez
  have product : g*(m*i+n*j-1)=0 := by linear_combination -bez
  refine ⟨(i,j),g,m,n,positive,?_,sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left positive.ne')⟩
  apply Prod.ext
  · change z.1+g*i=w.1
    have h : w.1-z.1=g*i := hi
    omega
  · change z.2+g*j=w.2
    have h : w.2-z.2=g*j := hj
    omega

theorem bezout_direction_nonzero {d : IntPoint} {m n : ℤ} (bez : m*d.1+n*d.2=1) :
    d≠(0,0) := by
  rintro rfl
  simp at bez

def coordinate (z : IntPoint) (m n : ℤ) (x : IntPoint) : ℤ :=
  m*(x.1-z.1)+n*(x.2-z.2)

theorem latticeRun_of_offset {z d x : IntPoint} {m n : ℤ} (bez : m*d.1+n*d.2=1)
    (parallel : determinant x d=determinant z d) :
    latticeRun z d (coordinate z m n x)=x := by
  unfold determinant at parallel
  apply Prod.ext
  · change z.1+(m*(x.1-z.1)+n*(x.2-z.2))*d.1=x.1
    linear_combination (x.1-z.1)*bez-n*parallel
  · change z.2+(m*(x.1-z.1)+n*(x.2-z.2))*d.2=x.2
    linear_combination (x.2-z.2)*bez+m*parallel

theorem latticeRun_injective {d : IntPoint} (different : d≠(0,0)) (z : IntPoint) :
    Function.Injective (latticeRun z d) := by
  intro t u eq
  by_contra neq
  have x : z.1+t*d.1=z.1+u*d.1 := congrArg Prod.fst eq
  have y : z.2+t*d.2=z.2+u*d.2 := congrArg Prod.snd eq
  have tX : (t-u)*d.1=0 := by linear_combination x
  have tY : (t-u)*d.2=0 := by linear_combination y
  exact different (Prod.ext ((mul_eq_zero.mp tX).resolve_left (sub_ne_zero.mpr neq))
    ((mul_eq_zero.mp tY).resolve_left (sub_ne_zero.mpr neq)))

private theorem lineMap_coord (p q : ℝ²) (t : ℝ) (i : Fin 2) :
    AffineMap.lineMap p q t i = t*(q i-p i)+p i := by
  rw [AffineMap.lineMap_apply_module']
  rfl

theorem collinear_offset {z d x : IntPoint} {g : ℤ}
    (member : planePoint x ∈ affineSpan ℝ {planePoint z,planePoint (latticeRun z d g)}) :
    determinant x d=determinant z d := by
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp member
  have first := congrArg (fun p : ℝ² => p 0) ht
  have second := congrArg (fun p : ℝ² => p 1) ht
  simp only [lineMap_coord,planePoint,planeXY_x,planeXY_y,latticeRun,Int.cast_add,Int.cast_mul]
    at first second
  have h : (x.1:ℝ)*d.2-(x.2:ℝ)*d.1 = (z.1:ℝ)*d.2-(z.2:ℝ)*d.1 := by
    linear_combination -(d.2:ℝ)*first+(d.1:ℝ)*second
  unfold determinant
  exact_mod_cast h

theorem latticeRun_member {z d : IntPoint} {g : ℤ} (nonzero : g≠0) (t : ℤ) :
    planePoint (latticeRun z d t) ∈ affineSpan ℝ {planePoint z,planePoint (latticeRun z d g)} := by
  have g0 : (g:ℝ)≠0 := by exact_mod_cast nonzero
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨(t:ℝ)/g, ?_⟩
  ext i
  fin_cases i
  · change AffineMap.lineMap (planePoint z) (planePoint (latticeRun z d g)) ((t:ℝ)/g) 0 =
      planePoint (latticeRun z d t) 0
    simp only [lineMap_coord,planePoint,planeXY_x,latticeRun,Int.cast_add,Int.cast_mul]
    field_simp [g0]
    ring
  · change AffineMap.lineMap (planePoint z) (planePoint (latticeRun z d g)) ((t:ℝ)/g) 1 =
      planePoint (latticeRun z d t) 1
    simp only [lineMap_coord,planePoint,planeXY_y,latticeRun,Int.cast_add,Int.cast_mul]
    field_simp [g0]
    ring

theorem latticeRun_offset (z d : IntPoint) (g : ℤ) :
    determinant (latticeRun z d g) d=determinant z d := by
  unfold determinant latticeRun
  ring

theorem span_eq_of_direction_offset {r z d : IntPoint} {g h m n : ℤ}
    (g0 : g≠0) (h0 : h≠0) (bez : m*d.1+n*d.2=1)
    (same : determinant r d=determinant z d) :
    affineSpan ℝ {planePoint r,planePoint (latticeRun r d h)} =
      affineSpan ℝ {planePoint z,planePoint (latticeRun z d g)} := by
  have member {x : IntPoint} (offset : determinant x d=determinant z d) :
      planePoint x ∈ affineSpan ℝ {planePoint z,planePoint (latticeRun z d g)} := by
    rw [← latticeRun_of_offset bez offset]
    exact latticeRun_member g0 _
  have different : planePoint r ≠ planePoint (latticeRun r d h) := by
    intro eq
    have e : latticeRun r d 0=latticeRun r d h := by
      have val := planeEmbedding.injective eq
      simpa [latticeRun] using val
    have zero := latticeRun_injective (bezout_direction_nonzero bez) r e
    exact h0 zero.symm
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne (member same)
    (member ((latticeRun_offset r d h).trans same)) different

end Erdos101IntegralEllipses

#print axioms Erdos101IntegralEllipses.primitive_segment
#print axioms Erdos101IntegralEllipses.latticeRun_of_offset
#print axioms Erdos101IntegralEllipses.collinear_offset
#print axioms Erdos101IntegralEllipses.span_eq_of_direction_offset
