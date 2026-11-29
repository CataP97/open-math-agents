import RichEllipseLine

/-! The gap and offset of four collinear points on two nonzero quadratic levels. -/
open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos101TwoLevelLines

open Finset Erdos101CurvedStrip Erdos101IntegralEllipses
open Erdos101Parabolic (planePoint planeEmbedding)
open private latticeHits mem_latticeHits onAffine_map from RichEllipseLine

def Form.negate (F : Form) : Form := ⟨-F.a,-F.b,-F.c⟩

private theorem negate_eval (F : Form) (p : IntPoint) : (Form.negate F).eval p = -F.eval p := by
  unfold Form.negate Form.eval
  ring

private theorem negate_discriminant (F : Form) : (Form.negate F).discriminant=F.discriminant := by
  unfold Form.negate Form.discriminant
  ring

def outerLevel (F : Form) (lo hi : ℤ) (d : IntPoint) : ℤ := if 0<F.eval d then hi else lo

structure LineData (F : Form) (lo hi : ℤ) (L : AffineSubspace ℝ ℝ²) where
  base : IntPoint
  direction : IntPoint
  scale : ℤ
  bezX : ℤ
  bezY : ℤ
  scaleNonzero : scale≠0
  bezout : bezX*direction.1+bezY*direction.2=1
  represents : L = affineSpan ℝ {planePoint base,planePoint (latticeRun base direction scale)}
  directionNonzero : F.eval direction≠0
  boundary : ℤ
  interior : ℤ
  boundaryPos : 0 < boundary
  interiorPos : 0 < interior
  gapFormula : hi-lo=((F.eval direction).natAbs : ℤ)*boundary*(boundary+interior)
  offsetFormula : F.discriminant*(determinant base direction)^2 =
    4*F.eval direction*outerLevel F lo hi direction-(F.eval direction)^2*(2*boundary+interior)^2

private theorem zero_direction_impossible {F : Form} {lo hi : ℤ} {z d : IntPoint} {m n : ℤ}
    {A : Finset ℤ} (disc : F.discriminant≠0) (low : lo≠0) (high : hi≠0) (levels : lo<hi)
    (bez : m*d.1+n*d.2=1) (count : A.card=4)
    (fits : ∀ t∈A, F.eval (latticeRun z d t)=lo ∨ F.eval (latticeRun z d t)=hi)
    (zero : F.eval d=0) : False := by
  by_cases linearZero : F.linear z d=0
  · have offs : F.discriminant*(determinant z d)^2=0 := by
      rw [←gram_identity,zero,linearZero]
      ring
    have det2 := (mul_eq_zero.mp offs).resolve_left disc
    rw [pow_two] at det2
    have det : determinant z d=0 := (mul_eq_zero.mp det2).elim id id
    have parallel : latticeRun (0,0) d (coordinate (0,0) m n z)=z :=
      latticeRun_of_offset bez (by simpa [determinant] using det)
    have base : F.eval z=0 := by
      rw [←parallel,restrict_form,zero]
      simp [poly,Form.linear,Form.eval]
    obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0<A.card)
    have val : F.eval (latticeRun z d t)=0 := by
      rw [restrict_form,zero,linearZero,base]
      simp [poly]
    rcases fits t ht with atLo | atHi
    · exact low (atLo.symm.trans val)
    · exact high (atHi.symm.trans val)
  · have maps : Set.MapsTo (fun t => F.eval (latticeRun z d t)) (A : Set ℤ)
        ({lo,hi} : Finset ℤ) := by
      intro t ht
      change F.eval (latticeRun z d t)∈({lo,hi} : Finset ℤ)
      simpa only [mem_insert,mem_singleton] using fits t ht
    have inj : Set.InjOn (fun t => F.eval (latticeRun z d t)) (A : Set ℤ) := by
      intro u _ v _ eq
      simp only [restrict_form,zero,poly,zero_mul,zero_add] at eq
      have cancelled : F.linear z d*(u-v)=0 := by linear_combination eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp cancelled).resolve_left linearZero)
    have atMost := card_le_card_of_injOn _ maps inj
    rw [count,card_pair levels.ne] at atMost
    omega

private theorem positive_gap_offset {F : Form} {lo hi u v w x : ℤ} {z d : IntPoint}
    (pos : 0<F.eval d) (lh : lo<hi) (uv : u<v) (vw : v<w) (wx : w<x)
    (atU : F.eval (latticeRun z d u)=lo ∨ F.eval (latticeRun z d u)=hi)
    (atV : F.eval (latticeRun z d v)=lo ∨ F.eval (latticeRun z d v)=hi)
    (atW : F.eval (latticeRun z d w)=lo ∨ F.eval (latticeRun z d w)=hi)
    (atX : F.eval (latticeRun z d x)=lo ∨ F.eval (latticeRun z d x)=hi) :
    hi-lo=F.eval d*(v-u)*((v-u)+(w-v)) ∧
      F.discriminant*(determinant z d)^2=4*F.eval d*hi-(F.eval d)^2*(2*(v-u)+(w-v))^2 := by
  simp only [restrict_form] at atU atV atW atX
  obtain ⟨outsideL,insideL,insideR,outsideR⟩ := ordered_levels pos lh uv vw wx atU atV atW atX
  obtain ⟨_,gap,width⟩ := boundary_gap pos uv vw wx outsideL insideL insideR outsideR
  have offset := offset_square (F:=F) (z:=z) (d:=d) (u:=u) (v:=x)
    (by omega) (by simpa only [restrict_form] using outsideL)
    (by simpa only [restrict_form] using outsideR)
  rw [width] at offset
  exact ⟨gap,offset⟩

theorem line_data {F : Form} {lo hi : ℤ} {S : Finset IntPoint} {L : AffineSubspace ℝ ℝ²}
    (disc : F.discriminant≠0) (low : lo≠0) (high : hi≠0) (levels : lo<hi)
    (legal : OnTwoLevels F lo hi S) (rich : L∈linesWithPointsFor 4 (S.map planeEmbedding : Set ℝ²)) :
    Nonempty (LineData F lo hi L) := by
  classical
  obtain ⟨x,hx,y,hy,diff,line⟩ := spanning_pair rich
  obtain ⟨z,_,rfl⟩ := mem_map.mp hx
  obtain ⟨w,_,rfl⟩ := mem_map.mp hy
  have zw : z≠w := fun e => diff (congrArg planeEmbedding e)
  obtain ⟨d,g,m,n,gpos,at_w,bez⟩ := primitive_segment zw
  have represents : L = affineSpan ℝ {planePoint z,planePoint (latticeRun z d g)} := by
    rw [at_w]
    exact line
  let T := latticeHits S L
  have count : T.card=4 := by
    have h := exact_four rich
    rw [onAffine_map,card_map] at h
    exact h
  have param (p : IntPoint) (hp : p∈T) : latticeRun z d (coordinate z m n p)=p := by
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
  have hit (u : ℤ) (hu : u∈A) : F.eval (latticeRun z d u)=lo ∨ F.eval (latticeRun z d u)=hi := by
    obtain ⟨p,hp,eq⟩ := mem_image.mp hu
    rw [←eq,param p hp]
    exact legal p (mem_latticeHits.mp hp).1
  have nonzero := fun h => zero_direction_impossible disc low high levels bez countA hit h
  let t := A.orderEmbOfFin countA
  have atT (i : Fin 4) := hit (t i) (A.orderEmbOfFin_mem countA i)
  have uv : t 0 < t 1 := t.strictMono (by decide)
  have vw : t 1 < t 2 := t.strictMono (by decide)
  have wx : t 2 < t 3 := t.strictMono (by decide)
  have formulas :
      hi-lo=((F.eval d).natAbs : ℤ)*(t 1-t 0)*((t 1-t 0)+(t 2-t 1)) ∧
      F.discriminant*(determinant z d)^2=4*F.eval d*outerLevel F lo hi d-
        (F.eval d)^2*(2*(t 1-t 0)+(t 2-t 1))^2 := by
    by_cases positive : 0<F.eval d
    · obtain ⟨gap,offset⟩ := positive_gap_offset positive levels uv vw wx (atT 0) (atT 1) (atT 2) (atT 3)
      exact ⟨by simpa only [Int.natAbs_of_nonneg positive.le] using gap,
        by simpa only [outerLevel,if_pos positive] using offset⟩
    · have neg : 0<(Form.negate F).eval d := by
        rw [negate_eval]
        exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt positive) nonzero)
      have inv (i : Fin 4) :
          (Form.negate F).eval (latticeRun z d (t i))=-hi ∨
            (Form.negate F).eval (latticeRun z d (t i))=-lo := by
        rw [negate_eval]
        rcases atT i with h | h
        · exact Or.inr (congrArg Neg.neg h)
        · exact Or.inl (congrArg Neg.neg h)
      obtain ⟨gap,offset⟩ := positive_gap_offset neg (neg_lt_neg levels) uv vw wx
        (inv 0) (inv 1) (inv 2) (inv 3)
      constructor
      · rw [Int.ofNat_natAbs_of_nonpos (le_of_not_gt positive)]
        rw [negate_eval] at gap
        linarith only [gap]
      · rw [outerLevel,if_neg positive]
        rw [negate_discriminant,negate_eval] at offset
        linear_combination offset
  exact ⟨⟨z,d,g,m,n,gpos.ne',bez,represents,nonzero,t 1-t 0,t 2-t 1,by omega,by omega,
    formulas.1,formulas.2⟩⟩

def LineData.oppositeDirection {F : Form} {lo hi : ℤ} {L : AffineSubspace ℝ ℝ²}
    (c : LineData F lo hi L) : LineData F lo hi L := by
  let d : IntPoint := (-c.direction.1,-c.direction.2)
  have same : F.eval d=F.eval c.direction := by dsimp [d,Form.eval]; ring
  have run : latticeRun c.base d (-c.scale)=latticeRun c.base c.direction c.scale := by
    apply Prod.ext <;> dsimp [d,latticeRun] <;> ring
  have offset : determinant c.base d = -determinant c.base c.direction := by
    dsimp [d,determinant]
    ring
  exact {
    base := c.base
    direction := d
    scale := -c.scale
    bezX := -c.bezX
    bezY := -c.bezY
    scaleNonzero := neg_ne_zero.mpr c.scaleNonzero
    bezout := by dsimp [d]; linear_combination c.bezout
    represents := by rw [run]; exact c.represents
    directionNonzero := by rw [same]; exact c.directionNonzero
    boundary := c.boundary
    interior := c.interior
    boundaryPos := c.boundaryPos
    interiorPos := c.interiorPos
    gapFormula := by rw [same]; exact c.gapFormula
    offsetFormula := by
      simp only [offset,neg_sq,same,outerLevel]
      exact c.offsetFormula
  }

end Erdos101TwoLevelLines

#print axioms Erdos101TwoLevelLines.line_data
#print axioms Erdos101TwoLevelLines.LineData.oppositeDirection
