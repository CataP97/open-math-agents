import QuadraticLines

/-! A divisor budget for lines through four marks on two quadratic graphs. -/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos101QuadraticPairs

open Finset Erdos101Parabolic Erdos101CurvedStrip

def quotientGap (p q : Quadratic) (u : ℤ) : ℤ :=
  let gap := q.eval u-p.eval u
  if q.leading ∣ gap then gap/q.leading else 0

def signedDivisors (n : ℤ) : Finset ℤ :=
  n.natAbs.divisors.image (fun d : ℕ => (d : ℤ)) ∪
    n.natAbs.divisors.image (fun d : ℕ => -(d : ℤ))

theorem factor_in_signedDivisors {d e n : ℤ} (hd : d ≠ 0) (he : e ≠ 0)
    (product : d*e=n) : d ∈ signedDivisors n := by
  have hmem : d.natAbs ∈ n.natAbs.divisors := by
    apply Nat.mem_divisors.mpr
    refine ⟨⟨e.natAbs,?_⟩,?_⟩
    · rw [←product,Int.natAbs_mul]
    · have hn : n ≠ 0 := product ▸ mul_ne_zero hd he
      simpa only [Ne,Int.natAbs_eq_zero] using hn
  rcases Int.natAbs_eq d with h | h
  · exact mem_union_left _ (mem_image.mpr ⟨_,hmem,h.symm⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨_,hmem,h.symm⟩)

theorem signedDivisors_card_bound (n : ℤ) :
    (signedDivisors n).card ≤ 2*n.natAbs.divisors.card := by
  unfold signedDivisors
  calc
    _ ≤ _ := card_union_le _ _
    _ ≤ n.natAbs.divisors.card + n.natAbs.divisors.card :=
      Nat.add_le_add card_image_le card_image_le
    _ = _ := by omega

private theorem different_abscissa {p q : Quadratic} {X Y : Finset ℤ} {c : ℝ×ℝ}
    (distinct : Disjoint ((hits p X (graphLine c)).map (marks p))
      ((hits q Y (graphLine c)).map (marks q)))
    {u r : ℤ} (hu : u∈hits p X (graphLine c)) (hr : r∈hits q Y (graphLine c)) : u ≠ r := by
  intro same
  have at_u := (mem_hits.mp hu).2
  have at_r := (mem_hits.mp hr).2
  have mark_eq := graph_abscissa_injective c at_u at_r (by simp [same])
  apply disjoint_left.mp distinct (mem_map.mpr ⟨u,hu,rfl⟩)
  exact mem_map.mpr ⟨r,hr,mark_eq.symm⟩

theorem code_factor {p q : Quadratic} (hq : q.leading ≠ 0)
    {X Y : Finset ℤ} {c : ℝ×ℝ}
    (distinct : Disjoint ((hits p X (graphLine c)).map (marks p))
      ((hits q Y (graphLine c)).map (marks q)))
    {u r s : ℤ} (hu : u∈hits p X (graphLine c))
    (hr : r∈hits q Y (graphLine c)) (hs : s∈hits q Y (graphLine c)) (rs : r ≠ s) :
    (u-r)*(u-s)=quotientGap p q u ∧ u-r ≠ 0 ∧ u-s ≠ 0 := by
  have at_u := mem_graphLine.mp (mem_hits.mp hu).2
  have at_r := mem_graphLine.mp (mem_hits.mp hr).2
  have at_s := mem_graphLine.mp (mem_hits.mp hs).2
  simp only [mark_x,mark_y] at at_u at_r at_s
  have h := eval_gap_factor rs at_u at_r at_s
  refine ⟨?_, sub_ne_zero.mpr (different_abscissa distinct hu hr),
    sub_ne_zero.mpr (different_abscissa distinct hu hs)⟩
  have divides : q.leading ∣ q.eval u-p.eval u := ⟨(u-r)*(u-s),h⟩
  unfold quotientGap
  dsimp only
  rw [if_pos divides,h,Int.mul_ediv_cancel_left _ hq]

private theorem partner {q : Quadratic} {Y : Finset ℤ} {L : AffineSubspace ℝ ℝ²}
    (two : (hits q Y L).card = 2) {r : ℤ} (hr : r∈hits q Y L) :
    ∃ s∈hits q Y L, r ≠ s := by
  have one : ((hits q Y L).erase r).card=1 := by rw [card_erase_of_mem hr,two]
  obtain ⟨s,hs⟩ := card_pos.mp (show 0<((hits q Y L).erase r).card by omega)
  obtain ⟨different,hs⟩ := mem_erase.mp hs
  exact ⟨s,hs,different.symm⟩

abbrev Code := Σ _ : ℤ, ℤ

noncomputable def codes (p q : Quadratic) (X Y : Finset ℤ)
    (L : AffineSubspace ℝ ℝ²) : Finset Code :=
  (hits p X L).sigma (fun u => (hits q Y L).image (fun r => u-r))

private theorem card_codes {p q : Quadratic} {X Y : Finset ℤ} {L : AffineSubspace ℝ ℝ²}
    (twoP : (hits p X L).card=2) (twoQ : (hits q Y L).card=2) :
    (codes p q X Y L).card=4 := by
  rw [codes,card_sigma]
  have each (u : ℤ) : ((hits q Y L).image (fun r => u-r)).card=2 := by
    rw [card_image_of_injective, twoQ]
    intro r s e
    change u-r=u-s at e
    omega
  simp only [each, sum_const, smul_eq_mul,twoP]

private theorem codes_in_budget {p q : Quadratic} (hp : p.leading ≠ 0) (hq : q.leading ≠ 0)
    {X Y : Finset ℤ} {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 (pointSet p q X Y : Set ℝ²)) :
    codes p q X Y L ⊆ X.sigma (fun u => signedDivisors (quotientGap p q u)) := by
  intro z hz
  obtain ⟨u,d⟩ := z
  obtain ⟨⟨c,rfl⟩,_,two,distinct⟩ := four_hits hp hq hL
  obtain ⟨hu,hd⟩ := mem_sigma.mp hz
  obtain ⟨r,hr,e⟩ := mem_image.mp hd
  change u-r=d at e
  subst d
  obtain ⟨s,hs,rs⟩ := partner two hr
  obtain ⟨product,d_ne,e_ne⟩ := code_factor hq distinct hu hr hs rs
  exact mem_sigma.mpr ⟨(mem_hits.mp hu).1,factor_in_signedDivisors d_ne e_ne product⟩

private theorem code_determines_line {p q : Quadratic} (hp : p.leading ≠ 0) (hq : q.leading ≠ 0)
    {X Y : Finset ℤ} {L K : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (pointSet p q X Y : Set ℝ²))
    (hK : K ∈ linesWithPointsFor 4 (pointSet p q X Y : Set ℝ²))
    {z : Code} (hzL : z∈codes p q X Y L) (hzK : z∈codes p q X Y K) : L = K := by
  obtain ⟨u,d⟩ := z
  obtain ⟨⟨c,rfl⟩,_,twoL,disjL⟩ := four_hits hp hq hL
  obtain ⟨⟨e,rfl⟩,_,twoK,disjK⟩ := four_hits hp hq hK
  obtain ⟨huL,hdL⟩ := mem_sigma.mp hzL
  obtain ⟨huK,hdK⟩ := mem_sigma.mp hzK
  obtain ⟨r,hrL,rd⟩ := mem_image.mp hdL
  obtain ⟨t,hrK,td⟩ := mem_image.mp hdK
  change u-r=d at rd
  change u-t=d at td
  have tr : t=r := by omega
  subst t
  obtain ⟨s,hsL,rs⟩ := partner twoL hrL
  obtain ⟨v,hsK,rv⟩ := partner twoK hrK
  obtain ⟨productL,d_ne,_⟩ := code_factor hq disjL huL hrL hsL rs
  obtain ⟨productK,_,_⟩ := code_factor hq disjK huK hrK hsK rv
  have sv := recover_partner d_ne productL productK
  subst v
  have different : mark q r ≠ mark q s := fun h => rs (mark_eq_iff.mp h).1
  have eqL := affineSpan_pair_eq_of_mem_of_mem_of_ne
    (mem_hits.mp hrL).2 (mem_hits.mp hsL).2 different
  have eqK := affineSpan_pair_eq_of_mem_of_mem_of_ne
    (mem_hits.mp hrK).2 (mem_hits.mp hsK).2 different
  exact eqL.symm.trans eqK

/-- Four distinct codes per line and two signs per divisor. -/
theorem quadratic_pair_line_bound {p q : Quadratic} (hp : p.leading ≠ 0) (hq : q.leading ≠ 0)
    (X Y : Finset ℤ) :
    2*(linesWithPointsFor 4 (pointSet p q X Y : Set ℝ²)).ncard ≤
      ∑ u∈X, (quotientGap p q u).natAbs.divisors.card := by
  classical
  let finite := finite_four_lines (pointSet p q X Y)
  let lines := finite.toFinset
  have known {L : AffineSubspace ℝ ℝ²} (h : L∈lines) :
      L ∈ linesWithPointsFor 4 (pointSet p q X Y : Set ℝ²) := finite.mem_toFinset.mp h
  have separate : (lines : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint (codes p q X Y) := by
    intro L hL K hK different
    exact disjoint_left.mpr (fun _ hA hB =>
      different (code_determines_line hp hq (known hL) (known hK) hA hB))
  have in_budget : lines.biUnion (codes p q X Y) ⊆
      X.sigma (fun u => signedDivisors (quotientGap p q u)) := by
    intro z hz
    obtain ⟨L,hL,hzL⟩ := mem_biUnion.mp hz
    exact codes_in_budget hp hq (known hL) hzL
  have line_cards {L : AffineSubspace ℝ ℝ²} (h : L∈lines) :
      (codes p q X Y L).card=4 := by
    obtain ⟨_,twoP,twoQ,_⟩ := four_hits hp hq (known h)
    exact card_codes twoP twoQ
  have total :
      4*lines.card ≤ 2*(∑ u∈X, (quotientGap p q u).natAbs.divisors.card) := calc
    _ = ∑ _L∈lines, 4 := by simp [Nat.mul_comm]
    _ = ∑ L∈lines, (codes p q X Y L).card := sum_congr rfl (fun _ h => (line_cards h).symm)
    _ = (lines.biUnion (codes p q X Y)).card := (card_biUnion separate).symm
    _ ≤ (X.sigma (fun u => signedDivisors (quotientGap p q u))).card := card_le_card in_budget
    _ = ∑ u∈X, (signedDivisors (quotientGap p q u)).card := card_sigma _ _
    _ ≤ ∑ u∈X, 2*(quotientGap p q u).natAbs.divisors.card :=
      sum_le_sum (fun _ _ => signedDivisors_card_bound _)
    _ = _ := (mul_sum _ _ _).symm
  rw [Set.ncard_eq_toFinset_card _ finite]
  change 2*lines.card ≤ _
  omega


theorem quadratic_pair_symmetric_bound {p q : Quadratic} (hp : p.leading ≠ 0)
    (hq : q.leading ≠ 0) (X Y : Finset ℤ) :
    2*(linesWithPointsFor 4 (pointSet p q X Y : Set ℝ²)).ncard ≤
      min (∑ u∈X, (quotientGap p q u).natAbs.divisors.card)
          (∑ v∈Y, (quotientGap q p v).natAbs.divisors.card) := by
  apply le_min (quadratic_pair_line_bound hp hq X Y)
  have swap : pointSet p q X Y = pointSet q p Y X := by
    classical
    unfold pointSet
    exact union_comm _ _
  rw [swap]
  exact quadratic_pair_line_bound hq hp Y X

end Erdos101QuadraticPairs

#print axioms Erdos101QuadraticPairs.factor_in_signedDivisors
#print axioms Erdos101QuadraticPairs.signedDivisors_card_bound
#print axioms Erdos101QuadraticPairs.code_factor
#print axioms Erdos101QuadraticPairs.quadratic_pair_line_bound
#print axioms Erdos101QuadraticPairs.quadratic_pair_symmetric_bound
