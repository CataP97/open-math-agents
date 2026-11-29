import QuarticMoments
import PairBudget

/-! Ordered lattice abscissae and the line they determine. -/
open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos101QuarticLines

open Finset Erdos101CurvedStrip
open Erdos101Parabolic (planePoint planeEmbedding graphLine mem_graphLine)

noncomputable def graphEmbedding (F : Quartic) : ℤ ↪ ℝ² where
  toFun x := planePoint (x,F.eval x)
  inj' := by
    intro x y equal
    have points := planeEmbedding.injective equal
    exact congrArg Prod.fst points

@[simp] theorem graph_x (F : Quartic) (x : ℤ) : graphEmbedding F x 0=(x : ℝ) := by
  simp [graphEmbedding,planePoint]

@[simp] theorem graph_y (F : Quartic) (x : ℤ) : graphEmbedding F x 1=(F.eval x : ℝ) := by
  simp [graphEmbedding,planePoint]

private noncomputable def hitIndices (F : Quartic) (X : Finset ℤ) (L : AffineSubspace ℝ ℝ²) : Finset ℤ := by
  classical
  exact X.filter (fun x => graphEmbedding F x∈L)

private theorem hit_indices_mem {F : Quartic} {X : Finset ℤ} {L : AffineSubspace ℝ ℝ²} {x : ℤ} :
    x∈hitIndices F X L ↔ x∈X ∧ graphEmbedding F x∈L := by
  classical
  exact mem_filter

private theorem line_hits_map (F : Quartic) (X : Finset ℤ) (L : AffineSubspace ℝ ℝ²) :
    onAffine (X.map (graphEmbedding F)) L = (hitIndices F X L).map (graphEmbedding F) := by
  classical
  ext p
  simp only [mem_onAffine,mem_map,hit_indices_mem]
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hL⟩
    exact ⟨x,⟨hx,hL⟩,rfl⟩
  · rintro ⟨x,⟨hx,hL⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,hL⟩

structure LineData (F : Quartic) (L : AffineSubspace ℝ ℝ²) where
  u : ℤ
  v : ℤ
  w : ℤ
  z : ℤ
  uv : u < v
  vw : v < w
  wz : w < z
  sum : F.a*first u v w z= -F.b
  pair : F.a*second u v w z=F.c
  represents : L=affineSpan ℝ {graphEmbedding F u,graphEmbedding F v}

theorem data_of_line {F : Quartic} {X : Finset ℤ} {L : AffineSubspace ℝ ℝ²}
    (rich : L∈linesWithPointsFor 4 (X.map (graphEmbedding F) : Set ℝ²)) :
    Nonempty (LineData F L) := by
  classical
  obtain ⟨p,hp,q,hq,different,span⟩ := spanning_pair rich
  obtain ⟨x,_,rfl⟩ := mem_map.mp hp
  obtain ⟨y,_,rfl⟩ := mem_map.mp hq
  have form : ∃ c, L=graphLine c := by
    rw [span]
    rcases line_form different with ⟨k,vert⟩ | finite
    · have xp := (mem_verticalAt.mp (vert ▸ left_mem_affineSpan_pair ℝ
          (graphEmbedding F x) (graphEmbedding F y)))
      have yp := (mem_verticalAt.mp (vert ▸ right_mem_affineSpan_pair ℝ
          (graphEmbedding F x) (graphEmbedding F y)))
      have ex : (x : ℝ)=y := by simpa only [graph_x] using xp.trans yp.symm
      have xy : x=y := by exact_mod_cast ex
      exact (different (congrArg (graphEmbedding F) xy)).elim
    · exact finite
  obtain ⟨c,atGraph⟩ := form
  let T := hitIndices F X L
  have count : T.card=4 := by
    have h := exact_four rich
    rwa [line_hits_map,card_map] at h
  let t := T.orderEmbOfFin count
  have mem (i : Fin 4) : graphEmbedding F (t i)∈L :=
    (hit_indices_mem.mp (T.orderEmbOfFin_mem count i)).2
  have evaluate (i : Fin 4) : (F.eval (t i) : ℝ)=c.1*(t i : ℝ)+c.2 := by
    have h := mem i
    rw [atGraph] at h
    simpa only [graph_x,graph_y] using mem_graphLine.mp h
  have uv : t 0<t 1 := t.strictMono (by decide)
  have vw : t 1<t 2 := t.strictMono (by decide)
  have wz : t 2<t 3 := t.strictMono (by decide)
  obtain ⟨firstEq,secondEq⟩ := moments_of_four_hits uv vw wz (evaluate 0) (evaluate 1) (evaluate 2) (evaluate 3)
  have firstOn := mem 0
  have secondOn := mem 1
  rw [span] at firstOn secondOn
  have same := affineSpan_pair_eq_of_mem_of_mem_of_ne firstOn secondOn
    (fun h => uv.ne ((graphEmbedding F).injective h))
  exact ⟨⟨t 0,t 1,t 2,t 3,uv,vw,wz,firstEq,secondEq,span.trans same.symm⟩⟩

theorem rich_line_divides_coefficients {F : Quartic} {X : Finset ℤ} {L : AffineSubspace ℝ ℝ²}
    (rich : L∈linesWithPointsFor 4 (X.map (graphEmbedding F) : Set ℝ²)) :
    F.a∣F.b ∧ F.a∣F.c := by
  obtain ⟨c⟩ := data_of_line rich
  exact ⟨⟨-first c.u c.v c.w c.z,by rw [mul_neg,c.sum,neg_neg]⟩,
    ⟨second c.u c.v c.w c.z,c.pair.symm⟩⟩

theorem no_rich_line_below_radius {F : Quartic} {X : Finset ℤ}
    (small : radiusNumerator F < 20*F.a^2) :
    linesWithPointsFor 4 (X.map (graphEmbedding F) : Set ℝ²)=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro L rich
  obtain ⟨c⟩ := data_of_line rich
  exact (not_lt_of_ge (radius_minimum c.uv c.vw c.wz c.sum c.pair)) small

end Erdos101QuarticLines

#print axioms Erdos101QuarticLines.graph_x
#print axioms Erdos101QuarticLines.graph_y
#print axioms Erdos101QuarticLines.data_of_line
#print axioms Erdos101QuarticLines.rich_line_divides_coefficients
#print axioms Erdos101QuarticLines.no_rich_line_below_radius
