import TwoLevelLines
import EllipseCounting

/-! Factor the gap into two directional factors and two positive line gaps. -/
open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos101TwoLevelLines

open Finset Erdos101CurvedStrip Erdos101IntegralEllipses
open Erdos101Parabolic (planeEmbedding)
open private square_and_sign from EllipseCounting

structure Factors where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Factors.form (f : Factors) : Form := ⟨f.a*f.c,f.a*f.d+f.b*f.c,f.b*f.d⟩
def Factors.first (f : Factors) (p : IntPoint) : ℤ := f.a*p.1+f.b*p.2
def Factors.second (f : Factors) (p : IntPoint) : ℤ := f.c*p.1+f.d*p.2
def Factors.det (f : Factors) : ℤ := f.a*f.d-f.b*f.c

theorem factor_eval (f : Factors) (p : IntPoint) :
    f.form.eval p=f.first p*f.second p := by
  unfold Factors.form Factors.first Factors.second Form.eval
  ring

theorem factor_discriminant (f : Factors) :
    f.form.discriminant=-(f.det)^2 := by
  unfold Factors.form Factors.det Form.discriminant
  ring

private theorem direction_of_factors {f : Factors} {p q : IntPoint} (full : f.det≠0)
    (first : f.first p=f.first q) (second : f.second p=f.second q) : p=q := by
  unfold Factors.first at first
  unfold Factors.second at second
  apply Prod.ext
  · have h : f.det*(p.1-q.1)=0 := by
      unfold Factors.det
      linear_combination f.d*first-f.b*second
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left full)
  · have h : f.det*(p.2-q.2)=0 := by
      unfold Factors.det
      linear_combination f.a*second-f.c*first
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left full)

private theorem exists_oriented {f : Factors} {lo hi : ℤ} {L : AffineSubspace ℝ ℝ²}
    (c : LineData f.form lo hi L) :
    Nonempty {r : LineData f.form lo hi L // 0 < f.first r.direction} := by
  by_cases positive : 0 < f.first c.direction
  · exact ⟨⟨c,positive⟩⟩
  · have nonzero : f.first c.direction≠0 := by
      intro zero
      exact c.directionNonzero (by rw [factor_eval,zero,zero_mul])
    refine ⟨⟨c.oppositeDirection,?_⟩⟩
    have neg : f.first c.oppositeDirection.direction = -f.first c.direction := by
      dsimp [LineData.oppositeDirection,Factors.first]
      ring
    rw [neg]
    exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt positive) nonzero)

abbrev FactorChoice := Σ _ : ℕ, Σ _ : ℕ, ℕ
abbrev SplitLabel := FactorChoice × Bool × Bool

noncomputable def lowerDivisors (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun d => d<n/d)

private theorem divisor_complement {n a : ℕ} (mem : a∈n.divisors) :
    n/a∈n.divisors ∧ n/(n/a)=a := by
  obtain ⟨⟨b,product⟩,n0⟩ := Nat.mem_divisors.mp mem
  have nz : a*b≠0 := by rw [←product]; exact n0
  obtain ⟨a0,b0⟩ := mul_ne_zero_iff.mp nz
  have u : n/a=b := by rw [product,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero a0)]
  rw [u]
  refine ⟨Nat.mem_divisors.mpr ⟨⟨a,by simpa only [mul_comm] using product⟩,n0⟩,?_⟩
  rw [product,mul_comm,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero b0)]

theorem lower_divisors_twice_le (n : ℕ) : 2*(lowerDivisors n).card≤n.divisors.card := by
  let upper := n.divisors.filter (fun d => n/d<d)
  have map : Set.MapsTo (fun a => n/a) ↑(lowerDivisors n) (upper : Set ℕ) := by
    intro a ha
    have h := mem_filter.mp (show a∈n.divisors.filter (fun d => d<n/d) from ha)
    obtain ⟨member,back⟩ := divisor_complement h.1
    change n/a∈n.divisors.filter (fun d => n/d<d)
    exact mem_filter.mpr ⟨member,by rw [back]; exact h.2⟩
  have inj : Set.InjOn (fun a => n/a) ↑(lowerDivisors n) := by
    intro a ha b hb same
    change n/a=n/b at same
    have pa := (divisor_complement (mem_filter.mp
      (show a∈n.divisors.filter (fun d => d<n/d) from ha)).1).2
    have pb := (divisor_complement (mem_filter.mp
      (show b∈n.divisors.filter (fun d => d<n/d) from hb)).1).2
    rw [←pa,←pb,same]
  have smaller := card_le_card_of_injOn _ map inj
  have disjoint : Disjoint (lowerDivisors n) upper := by
    apply disjoint_left.mpr
    intro a x y
    exact (not_lt_of_ge (mem_filter.mp (show a∈n.divisors.filter (fun d => d<n/d) from x)).2.le)
      (mem_filter.mp y).2
  have included : lowerDivisors n ∪ upper ⊆ n.divisors :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have summed := card_le_card included
  rw [card_union_of_disjoint disjoint] at summed
  omega

noncomputable def factorChoices (gap : ℕ) : Finset FactorChoice :=
  gap.divisors.sigma (fun a => (gap/a).divisors.sigma (fun b => lowerDivisors ((gap/a)/b)))

noncomputable def orderedFourFactorCount (gap : ℕ) : ℕ :=
  ∑ a ∈ gap.divisors, ∑ b ∈ (gap/a).divisors, ((gap/a)/b).divisors.card

theorem factor_choices_twice_le (gap : ℕ) : 2*(factorChoices gap).card≤orderedFourFactorCount gap := by
  simp only [factorChoices,orderedFourFactorCount,card_sigma,mul_sum]
  exact sum_le_sum (fun a _ => sum_le_sum (fun b _ => lower_divisors_twice_le (gap/a/b)))

private theorem factor_choice_mem {gap a b c d : ℕ} (positive : 0<gap)
    (product : gap=a*b*c*d) (strict : c<d) : (⟨a,⟨b,c⟩⟩ : FactorChoice)∈factorChoices gap := by
  have nz : a*b*c*d≠0 := by rw [←product]; exact positive.ne'
  obtain ⟨abc,d0⟩ := mul_ne_zero_iff.mp nz
  obtain ⟨ab,c0⟩ := mul_ne_zero_iff.mp abc
  obtain ⟨a0,b0⟩ := mul_ne_zero_iff.mp ab
  have u : gap/a=b*c*d := by
    rw [show gap=a*(b*c*d) by simpa only [mul_assoc] using product]
    exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero a0)
  have v : gap/a/b=c*d := by
    rw [u,mul_assoc]
    exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero b0)
  have rest : 0<gap/a := by
    rw [u]
    exact mul_pos (mul_pos (Nat.pos_of_ne_zero b0) (Nat.pos_of_ne_zero c0)) (Nat.pos_of_ne_zero d0)
  have last : 0<gap/a/b := by
    rw [v]
    exact mul_pos (Nat.pos_of_ne_zero c0) (Nat.pos_of_ne_zero d0)
  apply mem_sigma.mpr
  refine ⟨Nat.mem_divisors.mpr ⟨⟨b*c*d,by simpa only [mul_assoc] using product⟩,positive.ne'⟩,?_⟩
  apply mem_sigma.mpr
  refine ⟨Nat.mem_divisors.mpr ⟨⟨c*d,by simpa only [mul_assoc] using u⟩,rest.ne'⟩,?_⟩
  apply mem_filter.mpr
  exact ⟨Nat.mem_divisors.mpr ⟨⟨d,v⟩,last.ne'⟩,
    by rw [v,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero c0)]; exact strict⟩

private def labelOf {f : Factors} {lo hi : ℤ} {L : AffineSubspace ℝ ℝ²}
    (c : LineData f.form lo hi L) : SplitLabel :=
  (⟨(f.first c.direction).natAbs,⟨(f.second c.direction).natAbs,c.boundary.toNat⟩⟩,
    signBit (f.second c.direction),signBit (determinant c.base c.direction))

private noncomputable def labels (gap : ℕ) : Finset SplitLabel :=
  (factorChoices gap) ×ˢ ((univ : Finset Bool) ×ˢ (univ : Finset Bool))

private theorem label_mem {f : Factors} {lo hi : ℤ} {L : AffineSubspace ℝ ℝ²}
    (levels : lo<hi) (c : LineData f.form lo hi L) : labelOf c∈labels (hi-lo).toNat := by
  have right : 0 ≤ c.boundary+c.interior := by
    exact add_nonneg c.boundaryPos.le c.interiorPos.le
  have eq := congrArg Int.toNat c.gapFormula
  rw [Int.toNat_mul (mul_nonneg (Int.natCast_nonneg _) c.boundaryPos.le) right,
    Int.toNat_mul (Int.natCast_nonneg _) c.boundaryPos.le,Int.toNat_natCast,
    factor_eval,Int.natAbs_mul] at eq
  have strict : c.boundary.toNat < (c.boundary+c.interior).toNat := by
    have i := c.interiorPos
    have b := c.boundaryPos
    omega
  exact mem_product.mpr ⟨factor_choice_mem (by omega) eq strict,mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩

private theorem int_of_abs_sign {x y : ℤ} (ab : x.natAbs=y.natAbs) (sgn : signBit x=signBit y) :
    x=y := by
  apply square_and_sign _ sgn
  rcases Int.natAbs_eq_natAbs_iff.mp ab with equal | flipped
  · rw [equal]
  · rw [flipped,neg_sq]

private theorem split_label_identifies {f : Factors} {lo hi : ℤ} {L K : AffineSubspace ℝ ℝ²}
    (full : f.det≠0) (disc : f.form.discriminant≠0)
    (c : LineData f.form lo hi L) (e : LineData f.form lo hi K)
    (cPos : 0 < f.first c.direction) (ePos : 0 < f.first e.direction)
    (equal : labelOf c=labelOf e) : L=K := by
  have firstAbs := congrArg (fun k : SplitLabel => k.1.1) equal
  have secondAbs := congrArg (fun k : SplitLabel => k.1.2.1) equal
  have gapAbs := congrArg (fun k : SplitLabel => k.1.2.2) equal
  have secondSign := congrArg (fun k : SplitLabel => k.2.1) equal
  have offsetSign := congrArg (fun k : SplitLabel => k.2.2) equal
  have first : f.first c.direction=f.first e.direction := by
    have eq := congrArg (fun x : ℕ => (x : ℤ)) firstAbs
    change ((f.first c.direction).natAbs : ℤ)=((f.first e.direction).natAbs : ℤ) at eq
    simpa only [Int.natAbs_of_nonneg cPos.le,Int.natAbs_of_nonneg ePos.le] using eq
  have same := direction_of_factors full first (int_of_abs_sign secondAbs secondSign)
  have gap : c.boundary=e.boundary := by
    change c.boundary.toNat=e.boundary.toNat at gapAbs
    have p := c.boundaryPos
    have q := e.boundaryPos
    omega
  have one := c.gapFormula
  have two := e.gapFormula
  rw [←same,←gap] at two
  have cancel : (((f.form.eval c.direction).natAbs : ℤ)*c.boundary)*(c.interior-e.interior)=0 := by
    linear_combination two-one
  have norm : ((f.form.eval c.direction).natAbs : ℤ)≠0 := by
    exact_mod_cast Int.natAbs_ne_zero.mpr c.directionNonzero
  have inside := sub_eq_zero.mp ((mul_eq_zero.mp cancel).resolve_left (mul_ne_zero norm c.boundaryPos.ne'))
  have offC := c.offsetFormula
  have offE := e.offsetFormula
  rw [←same,←gap,←inside] at offE
  change signBit (determinant c.base c.direction)=signBit (determinant e.base e.direction) at offsetSign
  rw [←same] at offsetSign
  have product : f.form.discriminant*((determinant c.base c.direction)^2-
      (determinant e.base c.direction)^2)=0 := by
    linear_combination offC-offE
  have offsets := square_and_sign (sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left disc)) offsetSign
  rw [c.represents,e.represents,←same]
  exact span_eq_of_direction_offset e.scaleNonzero c.scaleNonzero c.bezout offsets

theorem split_four_line_bound {f : Factors} {lo hi : ℤ} {S : Finset IntPoint}
    (full : f.det≠0) (low : lo≠0) (high : hi≠0) (levels : lo<hi)
    (legal : OnTwoLevels f.form lo hi S) :
    (linesWithPointsFor 4 (S.map planeEmbedding : Set ℝ²)).ncard ≤
      2*orderedFourFactorCount (hi-lo).toNat := by
  classical
  have disc : f.form.discriminant≠0 := by
    rw [factor_discriminant]
    exact neg_ne_zero.mpr (pow_ne_zero _ full)
  let finite := finite_four_lines (S.map planeEmbedding)
  let T := finite.toFinset
  let data (L : {L // L∈T}) :
      {c : LineData f.form lo hi L.val // 0 < f.first c.direction} :=
    Classical.choice (exists_oriented (Classical.choice
      (line_data disc low high levels legal (finite.mem_toFinset.mp L.property))))
  let label (L : {L // L∈T}) : SplitLabel := labelOf (data L).1
  have mapped : Set.MapsTo label (T.attach : Set {L // L∈T}) ↑(labels (hi-lo).toNat) :=
    fun L _ => label_mem levels (data L).1
  have inj : Set.InjOn label (T.attach : Set {L // L∈T}) := by
    intro L _ K _ eq
    exact Subtype.ext (split_label_identifies full disc (data L).1 (data K).1 (data L).2 (data K).2 eq)
  have count := card_le_card_of_injOn label mapped inj
  rw [card_attach,labels,card_product,card_product] at count
  simp only [card_univ,Fintype.card_bool,Nat.reduceMul,Nat.mul_comm _ 4] at count
  rw [Set.ncard_eq_toFinset_card _ finite]
  change T.card ≤ 2*orderedFourFactorCount (hi-lo).toNat
  have symmetry := factor_choices_twice_le (hi-lo).toNat
  omega

end Erdos101TwoLevelLines

#print axioms Erdos101TwoLevelLines.factor_eval
#print axioms Erdos101TwoLevelLines.factor_discriminant
#print axioms Erdos101TwoLevelLines.lower_divisors_twice_le
#print axioms Erdos101TwoLevelLines.factor_choices_twice_le
#print axioms Erdos101TwoLevelLines.split_four_line_bound
