import RichEllipseLine

/-! Count the direction, gap and offset sign of every four-point line. -/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos101IntegralEllipses

open Finset Erdos101CurvedStrip
open Erdos101Parabolic (planePoint planeEmbedding)

noncomputable def directionBox (F : Form) (gap : ℤ) : Finset IntPoint :=
  let M := 4*F.a*gap
  ((Icc (-M) M) ×ˢ (Icc (-M) M)).image (fun p => ((p.1-F.b*p.2)/(2*F.a),p.2))

noncomputable def admissibleDirections (F : Form) (gap : ℤ) : Finset IntPoint :=
  (directionBox F gap).filter (fun d =>
    Int.gcd d.1 d.2=1 ∧ 0 < F.eval d ∧ F.eval d∣gap)

private theorem abs_bounded_by_square {x M : ℤ} (h : x^2 ≤ M) : -M ≤ x ∧ x ≤ M := by
  have positiveM := (sq_nonneg x).trans h
  by_cases hx : 0 ≤ x
  · by_cases zero : x=0
    · constructor <;> omega
    · have plus : 0 ≤ x*(x-1) := mul_nonneg hx (by omega)
      exact ⟨by omega,by nlinarith only [h,plus]⟩
  · have minus : 0 ≤ (-x)*((-x)-1) := mul_nonneg (by omega) (by omega)
    exact ⟨by nlinarith only [h,minus],by omega⟩

theorem direction_in_box {F : Form} {gap : ℤ} {d : IntPoint} (a : 0 < F.a)
    (delta : 0 < F.discriminant) (h : F.eval d ≤ gap) : d∈directionBox F gap := by
  let x := 2*F.a*d.1+F.b*d.2
  let y := d.2
  let M := 4*F.a*gap
  have same : x^2+F.discriminant*y^2=4*F.a*F.eval d := completed_square F d
  have upper : 4*F.a*F.eval d ≤ M := mul_le_mul_of_nonneg_left h (by positivity)
  have term : 0 ≤ F.discriminant*y^2 := by positivity
  have x2 : x^2 ≤ M := by linarith
  have dy : 0 ≤ (F.discriminant-1)*y^2 := mul_nonneg (by omega) (sq_nonneg _)
  have y2 : y^2 ≤ M := by nlinarith only [same, upper, dy, sq_nonneg x]
  have hx : x∈Icc (-M) M := mem_Icc.mpr (abs_bounded_by_square x2)
  have hy : y∈Icc (-M) M := mem_Icc.mpr (abs_bounded_by_square y2)
  apply mem_image.mpr
  refine ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,?_⟩
  apply Prod.ext
  · have nonzero : 2*F.a≠0 := by positivity
    have fact : x-F.b*y=2*F.a*d.1 := by dsimp [x,y]; ring
    change (x-F.b*y)/(2*F.a)=d.1
    rw [fact,Int.mul_ediv_cancel_left _ nonzero]
  · rfl

theorem gcd_eq_one_of_bezout {d : IntPoint} {m n : ℤ} (bez : m*d.1+n*d.2=1) :
    Int.gcd d.1 d.2=1 := by
  have l := dvd_mul_of_dvd_right (Int.gcd_dvd_left d.1 d.2) m
  have r := dvd_mul_of_dvd_right (Int.gcd_dvd_right d.1 d.2) n
  have b := dvd_add l r
  rw [bez] at b
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (by simpa using b))

abbrev Label := Σ _ : IntPoint, ℕ × Bool

def signBit (x : ℤ) : Bool := decide (0 ≤ x)

def labelOf {F : Form} {lo hi : ℤ} {L : AffineSubspace ℝ ℝ²} (c : RichData F lo hi L) :
    Label := ⟨c.direction, c.boundary.toNat, signBit (determinant c.base c.direction)⟩

noncomputable def possibleLabels (F : Form) (gap : ℤ) : Finset Label :=
  (admissibleDirections F gap).sigma (fun d =>
    ((gap/F.eval d).toNat.divisors) ×ˢ (univ : Finset Bool))

private theorem label_allowed {F : Form} {lo hi : ℤ} {L : AffineSubspace ℝ ℝ²}
    (a : 0 < F.a) (delta : 0 < F.discriminant) (c : RichData F lo hi L) :
    labelOf c∈possibleLabels F (hi-lo) := by
  let A := F.eval c.direction
  have Apos : 0 < A := positive_direction a delta (bezout_direction_nonzero c.bezout)
  have h := c.boundaryPos
  have s := c.innerPos
  have inside : 1 ≤ c.boundary*(c.boundary+c.inner) := by
    have pos : 0 < c.boundary*(c.boundary+c.inner) := mul_pos h (by omega)
    omega
  have range : A ≤ hi-lo := by
    have e : hi-lo = A*(c.boundary*(c.boundary+c.inner)) := by
      rw [c.gapFormula]
      exact mul_assoc _ _ _
    rw [e]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left inside Apos.le
  have div : A∣hi-lo := ⟨c.boundary*(c.boundary+c.inner),by rw [c.gapFormula,mul_assoc]⟩
  have eq : (hi-lo)/A = c.boundary*(c.boundary+c.inner) := by
    rw [c.gapFormula,mul_assoc,Int.mul_ediv_cancel_left _ Apos.ne']
  have nt := congrArg Int.toNat eq
  rw [Int.toNat_mul h.le (by omega)] at nt
  have n0 : ((hi-lo)/A).toNat ≠ 0 := by
    have hpos : 0 < c.boundary*(c.boundary+c.inner) := mul_pos h (by omega)
    rw [eq]
    omega
  have near : c.direction∈admissibleDirections F (hi-lo) :=
    mem_filter.mpr ⟨direction_in_box a delta range,gcd_eq_one_of_bezout c.bezout,Apos,div⟩
  have hdiv : c.boundary.toNat∈((hi-lo)/A).toNat.divisors :=
    Nat.mem_divisors.mpr ⟨⟨(c.boundary+c.inner).toNat,nt⟩,n0⟩
  exact mem_sigma.mpr ⟨near,mem_product.mpr ⟨hdiv,mem_univ _⟩⟩

private theorem square_and_sign {x y : ℤ} (same : x^2=y^2) (sgn : signBit x=signBit y) :
    x=y := by
  have cases : (x-y)*(x+y)=0 := by linear_combination same
  rcases mul_eq_zero.mp cases with h | h
  · omega
  · have signs : (0 ≤ x) ↔ (0 ≤ y) := by
      simpa only [signBit,decide_eq_true_eq] using Bool.eq_iff_iff.mp sgn
    by_cases hx : 0 ≤ x
    · have hy := signs.mp hx
      omega
    · have hy := mt signs.mpr hx
      omega

theorem label_identifies_line {F : Form} {lo hi : ℤ} {L K : AffineSubspace ℝ ℝ²}
    (a : 0 < F.a) (delta : 0 < F.discriminant) (c : RichData F lo hi L) (d : RichData F lo hi K)
    (same : labelOf c=labelOf d) : L=K := by
  have sameDir : c.direction=d.direction := congrArg Sigma.fst same
  have pairEq : (c.boundary.toNat,signBit (determinant c.base c.direction)) =
      (d.boundary.toNat,signBit (determinant d.base d.direction)) := congrArg (fun x : Label => x.2) same
  have nearEq := congrArg Prod.fst pairEq
  have signEq := congrArg Prod.snd pairEq
  have boundary : c.boundary=d.boundary := by
    have a := c.boundaryPos
    have b := d.boundaryPos
    omega
  have pos := positive_direction a delta (bezout_direction_nonzero c.bezout)
  have first := c.gapFormula
  have second := d.gapFormula
  rw [←sameDir,←boundary] at second
  have gap : (F.eval c.direction*c.boundary)*(c.inner-d.inner)=0 := by
    linear_combination second-first
  have inner : c.inner=d.inner := sub_eq_zero.mp
    ((mul_eq_zero.mp gap).resolve_left (mul_ne_zero pos.ne' c.boundaryPos.ne'))
  have offsetC := c.offsetFormula
  have offsetD := d.offsetFormula
  rw [←sameDir,←boundary,←inner] at offsetD
  rw [←sameDir] at signEq
  have squares : F.discriminant*((determinant c.base c.direction)^2-
      (determinant d.base c.direction)^2)=0 := by
    linear_combination offsetC-offsetD
  have offsets := square_and_sign
    (sub_eq_zero.mp ((mul_eq_zero.mp squares).resolve_left delta.ne')) signEq
  rw [c.represents,d.represents,←sameDir]
  exact span_eq_of_direction_offset d.scalePos.ne' c.scalePos.ne' c.bezout offsets

theorem four_line_divisor_bound {F : Form} {lo hi : ℤ} {S : Finset IntPoint}
    (a : 0 < F.a) (delta : 0 < F.discriminant) (levels : lo < hi) (fits : OnTwoLevels F lo hi S) :
    (linesWithPointsFor 4 (S.map planeEmbedding : Set ℝ²)).ncard ≤
      2*(∑ d∈admissibleDirections F (hi-lo), ((hi-lo)/F.eval d).toNat.divisors.card) := by
  classical
  let finite := finite_four_lines (S.map planeEmbedding)
  let T := finite.toFinset
  let data (L : {L // L∈T}) : RichData F lo hi L.val :=
    Classical.choice (line_rich_data a delta levels fits (finite.mem_toFinset.mp L.property))
  let label (L : {L // L∈T}) : Label := labelOf (data L)
  have mapped : Set.MapsTo label (T.attach : Set {L // L∈T}) (possibleLabels F (hi-lo) : Set Label) :=
    fun L _ => label_allowed a delta (data L)
  have inj : Set.InjOn label (T.attach : Set {L // L∈T}) := by
    intro L _ K _ eq
    exact Subtype.ext (label_identifies_line a delta (data L) (data K) eq)
  have count := Finset.card_le_card_of_injOn label mapped inj
  rw [Finset.card_attach,possibleLabels,card_sigma] at count
  simp only [card_product, Fintype.card_bool, Finset.card_univ, mul_comm _ 2, ←mul_sum] at count
  rw [Set.ncard_eq_toFinset_card _ finite]
  exact count

end Erdos101IntegralEllipses

#print axioms Erdos101IntegralEllipses.direction_in_box
#print axioms Erdos101IntegralEllipses.gcd_eq_one_of_bezout
#print axioms Erdos101IntegralEllipses.label_identifies_line
#print axioms Erdos101IntegralEllipses.four_line_divisor_bound
