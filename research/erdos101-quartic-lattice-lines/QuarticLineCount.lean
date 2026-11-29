import QuarticLineData
import EllipseCounting

/-! Encode a four-point quartic line by two ordered coordinates and one sign. -/
open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos101QuarticLines

open Finset
open Erdos101CurvedStrip
open Erdos101IntegralEllipses (signBit)
open private square_and_sign from EllipseCounting

def radiusSquared (F : Quartic) : ℕ := (radiusNumerator F/F.a^2).toNat

private def coordinates {F : Quartic} {L : AffineSubspace ℝ ℝ²} (c : LineData F L) : ℤ×ℤ×ℤ :=
  threeCoordinates c.u c.v c.w c.z

private theorem coordinate_sizes {F : Quartic} {L : AffineSubspace ℝ ℝ²} (c : LineData F L) :
    2≤(coordinates c).2.1 ∧ (coordinates c).2.1+2≤(coordinates c).1 := by
  have u := c.uv
  have v := c.vw
  have w := c.wz
  dsimp [coordinates,threeCoordinates]
  omega

private theorem radius_of_data {F : Quartic} {L : AffineSubspace ℝ ℝ²} (nonzero : F.a≠0)
    (c : LineData F L) :
    (radiusSquared F : ℤ) = (coordinates c).1^2+(coordinates c).2.1^2+(coordinates c).2.2^2 := by
  let r := coordinates c
  have identity : F.a^2*(r.1^2+r.2.1^2+r.2.2^2)=radiusNumerator F := squared_radius c.sum c.pair
  have eq : radiusNumerator F/F.a^2=r.1^2+r.2.1^2+r.2.2^2 := by
    rw [←identity,Int.mul_ediv_cancel_left _ (pow_ne_zero _ nonzero)]
  unfold radiusSquared
  rw [eq,Int.toNat_of_nonneg (by positivity)]

private def labelOf {F : Quartic} {L : AffineSubspace ℝ ℝ²} (c : LineData F L) : Finset ℕ × Bool :=
  let r := coordinates c
  ({r.2.1.toNat-1,r.1.toNat-2},signBit r.2.2)

private noncomputable def labels (F : Quartic) : Finset (Finset ℕ × Bool) :=
  (Icc 1 (Nat.sqrt (radiusSquared F)-2)).powersetCard 2 ×ˢ (univ : Finset Bool)

private theorem label_allowed {F : Quartic} {L : AffineSubspace ℝ ℝ²} (nonzero : F.a≠0)
    (c : LineData F L) : labelOf c∈labels F := by
  let r := coordinates c
  obtain ⟨y,x⟩ := coordinate_sizes c
  change 2≤r.2.1 at y
  change r.2.1+2≤r.1 at x
  have x0 : 0≤r.1 := by omega
  have y0 : 0≤r.2.1 := by omega
  have square : r.1.toNat^2≤radiusSquared F := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_pow,Int.toNat_of_nonneg x0,radius_of_data nonzero c]
    have p := sq_nonneg r.2.1
    have q := sq_nonneg r.2.2
    linarith
  have cap := Nat.le_sqrt'.mpr square
  have order : r.2.1.toNat-1 < r.1.toNat-2 := by omega
  have left : r.2.1.toNat-1∈Icc 1 (Nat.sqrt (radiusSquared F)-2) := mem_Icc.mpr (by omega)
  have right : r.1.toNat-2∈Icc 1 (Nat.sqrt (radiusSquared F)-2) := mem_Icc.mpr (by omega)
  have subset : ({r.2.1.toNat-1,r.1.toNat-2}:Finset ℕ) ⊆ Icc 1 (Nat.sqrt (radiusSquared F)-2) :=
    insert_subset left (singleton_subset_iff.mpr right)
  exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset,card_pair order.ne⟩,mem_univ _⟩

private theorem pair_small_big {a b c d : ℕ} (ab : a < b) (cd : c < d)
    (equal : ({a,b} : Finset ℕ)={c,d}) : a=c ∧ b=d := by
  have smallA : a∈({c,d} : Finset ℕ) := equal ▸ mem_insert_self _ _
  have smallC : c∈({a,b} : Finset ℕ) := equal.symm ▸ mem_insert_self _ _
  have bigB : b∈({c,d} : Finset ℕ) := equal ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert,mem_singleton] at smallA smallC bigB
  constructor
  · rcases smallA with h | h
    · exact h
    · rcases smallC with j | j <;> omega
  · rcases bigB with h | h
    · rcases smallC with j | j <;> omega
    · exact h

private theorem label_identifies {F : Quartic} {L K : AffineSubspace ℝ ℝ²} (nonzero : F.a≠0)
    (c : LineData F L) (e : LineData F K) (equal : labelOf c=labelOf e) : L=K := by
  let r := coordinates c
  let t := coordinates e
  obtain ⟨ry,rx⟩ := coordinate_sizes c
  obtain ⟨ty,tx⟩ := coordinate_sizes e
  change 2≤r.2.1 at ry
  change r.2.1+2≤r.1 at rx
  change 2≤t.2.1 at ty
  change t.2.1+2≤t.1 at tx
  have orderedR : r.2.1.toNat-1 < r.1.toNat-2 := by omega
  have orderedT : t.2.1.toNat-1 < t.1.toNat-2 := by omega
  have ⟨sameSmall,sameBig⟩ := pair_small_big orderedR orderedT (congrArg Prod.fst equal)
  have sameY : r.2.1=t.2.1 := by omega
  have sameX : r.1=t.1 := by omega
  have eqR := radius_of_data nonzero c
  have eqT := radius_of_data nonzero e
  change (radiusSquared F : ℤ)=r.1^2+r.2.1^2+r.2.2^2 at eqR
  change (radiusSquared F : ℤ)=t.1^2+t.2.1^2+t.2.2^2 at eqT
  rw [←sameX,←sameY] at eqT
  have square : r.2.2^2=t.2.2^2 := by linarith only [eqR,eqT]
  have sameZ := square_and_sign square (congrArg Prod.snd equal)
  have product : F.a*(first c.u c.v c.w c.z-first e.u e.v e.w e.z)=0 := by
    rw [mul_sub,c.sum,e.sum,sub_self]
  have total := sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left nonzero)
  dsimp [r,t,coordinates,threeCoordinates] at sameX sameY sameZ
  unfold first at total
  have sameU : c.u=e.u := by omega
  have sameV : c.v=e.v := by omega
  rw [c.represents,e.represents,sameU,sameV]

theorem quartic_four_line_bound {F : Quartic} {X : Finset ℤ} (nonzero : F.a≠0) :
    (linesWithPointsFor 4 (X.map (graphEmbedding F) : Set ℝ²)).ncard ≤
      2*(Nat.sqrt (radiusSquared F)-2).choose 2 := by
  classical
  let finite := finite_four_lines (X.map (graphEmbedding F))
  let T := finite.toFinset
  let data (L : {L // L∈T}) : LineData F L.val :=
    Classical.choice (data_of_line (finite.mem_toFinset.mp L.property))
  let key (L : {L // L∈T}) : Finset ℕ × Bool := labelOf (data L)
  have maps : Set.MapsTo key (T.attach : Set {L // L∈T}) ↑(labels F) :=
    fun L _ => label_allowed nonzero (data L)
  have inj : Set.InjOn key (T.attach : Set {L // L∈T}) := by
    intro L _ K _ same
    exact Subtype.ext (label_identifies nonzero (data L) (data K) same)
  have count := card_le_card_of_injOn key maps inj
  rw [card_attach,labels,card_product,card_powersetCard,card_univ,Fintype.card_bool] at count
  rw [Set.ncard_eq_toFinset_card _ finite]
  change T.card ≤ _
  simpa [Nat.card_Icc,Nat.mul_comm] using count

end Erdos101QuarticLines

#print axioms Erdos101QuarticLines.quartic_four_line_bound
