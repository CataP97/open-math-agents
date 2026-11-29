import LatticeLine

/-! Each actual four-point line has a direction, a boundary gap and an offset. -/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos101IntegralEllipses

open Finset Erdos101CurvedStrip
open Erdos101Parabolic (planePoint planeEmbedding)

def OnTwoLevels (F : Form) (lo hi : ℤ) (S : Finset IntPoint) : Prop :=
  ∀ p∈S, F.eval p=lo ∨ F.eval p=hi

structure RichData (F : Form) (lo hi : ℤ) (L : AffineSubspace ℝ ℝ²) where
  base : IntPoint
  direction : IntPoint
  scale : ℤ
  bezX : ℤ
  bezY : ℤ
  scalePos : 0 < scale
  bezout : bezX*direction.1+bezY*direction.2=1
  represents : L = affineSpan ℝ {planePoint base,planePoint (latticeRun base direction scale)}
  boundary : ℤ
  inner : ℤ
  boundaryPos : 0 < boundary
  innerPos : 0 < inner
  gapFormula : hi-lo=F.eval direction*boundary*(boundary+inner)
  offsetFormula : F.discriminant*(determinant base direction)^2 =
    4*F.eval direction*hi-(F.eval direction)^2*(2*boundary+inner)^2

private noncomputable def latticeHits (S : Finset IntPoint) (L : AffineSubspace ℝ ℝ²) :
    Finset IntPoint := by
  classical
  exact S.filter (fun x => planePoint x∈L)

private theorem mem_latticeHits {S : Finset IntPoint} {L : AffineSubspace ℝ ℝ²} {x : IntPoint} :
    x∈latticeHits S L ↔ x∈S ∧ planePoint x∈L := by
  classical
  exact mem_filter

private theorem onAffine_map (S : Finset IntPoint) (L : AffineSubspace ℝ ℝ²) :
    onAffine (S.map planeEmbedding) L =
      (latticeHits S L).map planeEmbedding := by
  classical
  ext p
  simp only [mem_onAffine,mem_map,mem_latticeHits]
  change ((∃ a∈S, planePoint a=p) ∧ p∈L) ↔ ∃ a, (a∈S ∧ planePoint a∈L) ∧ planePoint a=p
  constructor
  · rintro ⟨⟨a,ha,rfl⟩,h⟩
    exact ⟨a,⟨ha,h⟩,rfl⟩
  · rintro ⟨a,⟨ha,h⟩,rfl⟩
    exact ⟨⟨a,ha,rfl⟩,h⟩

theorem line_rich_data {F : Form} {lo hi : ℤ} {S : Finset IntPoint} {L : AffineSubspace ℝ ℝ²}
    (a : 0 < F.a) (delta : 0 < F.discriminant) (levels : lo < hi) (legal : OnTwoLevels F lo hi S)
    (rich : L∈linesWithPointsFor 4 (S.map planeEmbedding : Set ℝ²)) :
    Nonempty (RichData F lo hi L) := by
  classical
  obtain ⟨x,hx,y,hy,diff,line⟩ := spanning_pair rich
  obtain ⟨z,_,rfl⟩ := mem_map.mp hx
  obtain ⟨w,_,rfl⟩ := mem_map.mp hy
  have zw : z ≠ w := fun e => diff (congrArg planeEmbedding e)
  obtain ⟨d,g,m,n,gpos,at_w,bez⟩ := primitive_segment zw
  have represents : L = affineSpan ℝ {planePoint z,planePoint (latticeRun z d g)} := by
    rw [at_w]
    exact line
  let T := latticeHits S L
  have count : T.card=4 := by
    have h := exact_four rich
    rw [onAffine_map,card_map] at h
    exact h
  have param (p : IntPoint) (hp : p∈T) :
      latticeRun z d (coordinate z m n p)=p := by
    have on : planePoint p∈L := (mem_latticeHits.mp hp).2
    rw [represents] at on
    exact latticeRun_of_offset bez (collinear_offset on)
  have inj : Set.InjOn (coordinate z m n) (T : Set IntPoint) := by
    intro p hp q hq same
    rw [←param p hp,←param q hq,same]
  let A := T.image (coordinate z m n)
  have countA : A.card=4 := by
    rw [show A=T.image (coordinate z m n) from rfl, card_image_of_injOn inj]
    exact count
  let t := A.orderEmbOfFin countA
  have hit (i : Fin 4) :
      F.eval (latticeRun z d (t i))=lo ∨ F.eval (latticeRun z d (t i))=hi := by
    have ht : t i∈A := A.orderEmbOfFin_mem countA i
    obtain ⟨p,hp,eq⟩ := mem_image.mp ht
    rw [←eq,param p hp]
    exact legal p (mem_latticeHits.mp hp).1
  have uv : t 0 < t 1 := t.strictMono (by decide)
  have vw : t 1 < t 2 := t.strictMono (by decide)
  have wz : t 2 < t 3 := t.strictMono (by decide)
  have pd := positive_direction a delta (bezout_direction_nonzero bez)
  obtain ⟨at_u,at_v,at_w,at_z⟩ := ordered_levels pd levels uv vw wz
    (by simpa only [restrict_form] using hit 0) (by simpa only [restrict_form] using hit 1)
    (by simpa only [restrict_form] using hit 2) (by simpa only [restrict_form] using hit 3)
  obtain ⟨_,gap,width⟩ := boundary_gap pd uv vw wz at_u at_v at_w at_z
  have offset := offset_square (F:=F) (z:=z) (d:=d) (u:=t 0) (v:=t 3)
    (by omega) (by simpa only [restrict_form] using at_u) (by simpa only [restrict_form] using at_z)
  rw [width] at offset
  exact ⟨{
    base := z
    direction := d
    scale := g
    bezX := m
    bezY := n
    scalePos := gpos
    bezout := bez
    represents := represents
    boundary := t 1-t 0
    inner := t 2-t 1
    boundaryPos := by omega
    innerPos := by omega
    gapFormula := gap
    offsetFormula := offset
  }⟩

end Erdos101IntegralEllipses

#print axioms Erdos101IntegralEllipses.line_rich_data
