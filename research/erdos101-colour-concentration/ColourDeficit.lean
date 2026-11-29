import ColourPairBudget
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases

/-! The exact pair deficit of a four-point family after removing blue-rich lines. -/

namespace Erdos101ColourConcentration

open Finset

variable {α : Type*} [DecidableEq α]

def sparseBlueLines (F : Finset (Finset α)) (B : Finset α) : Finset (Finset α) :=
  F.filter (fun L => (L∩B).card≤2)

private theorem colour_partition {L R B : Finset α} (inside : L⊆R∪B)
    (separate : Disjoint R B) : (L∩R).card + (L∩B).card = L.card := by
  have apart : Disjoint (L∩R) (L∩B) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (Finset.disjoint_left.mp separate) (Finset.mem_inter.mp hp).2 (Finset.mem_inter.mp hq).2
  have covers : (L∩R)∪(L∩B)=L := by
    ext p
    constructor
    · intro h
      exact (Finset.mem_union.mp h).elim
        (fun hl => (Finset.mem_inter.mp hl).1) (fun hr => (Finset.mem_inter.mp hr).1)
    · intro h
      exact Finset.mem_union.mpr ((Finset.mem_union.mp (inside h)).elim
        (fun r => Or.inl (Finset.mem_inter.mpr ⟨h,r⟩)) (fun b => Or.inr (Finset.mem_inter.mpr ⟨h,b⟩)))
  calc
    _ = ((L∩R)∪(L∩B)).card := (Finset.card_union_of_disjoint apart).symm
    _ = _ := congrArg Finset.card covers

private theorem four_row_weights {r b : ℕ} (total : r+b=4) (blue : b≤2) :
    2≤r*r-r ∧ 2*(r*r-r)+5*(r*b)=24+3*(if r=3 then 1 else 0) := by
  have r_two : 2≤r := by omega
  have r_four : r≤4 := by omega
  interval_cases r <;> interval_cases b <;> first | omega | decide

def redPairsUsed (G : Finset (Finset α)) (R : Finset α) : ℕ :=
  ∑ L∈G, (L∩R).offDiag.card

def mixedPairsUsed (G : Finset (Finset α)) (R B : Finset α) : ℕ :=
  ∑ L∈G, (L∩R).card*(L∩B).card

theorem exact_colour_deficit {F : Finset (Finset α)} {R B : Finset α}
    (unique : UniquePairLines F) (separate : Disjoint R B)
    (inside : ∀ L∈F, L⊆R∪B) (four : ∀ L∈F, L.card=4) :
    let G := sparseBlueLines F B
    let C := (G.filter (fun L => (L∩R).card=3)).card
    let U := R.offDiag.card - redPairsUsed G R
    let V := R.card*B.card - mixedPairsUsed G R B
    24*G.card+3*C+2*U+5*V = 2*R.offDiag.card+5*(R.card*B.card) := by
  intro G C U V
  have sub : G⊆F := Finset.filter_subset _ _
  have uniqueness : UniquePairLines G := fun L hL M hM ne => unique L (sub hL) M (sub hM) ne
  have at_line {L : Finset α} (hL : L∈G) :
      2*(L∩R).offDiag.card+5*((L∩R).card*(L∩B).card)
        = 24+3*(if (L∩R).card=3 then 1 else 0) := by
    have sum := (colour_partition (inside L (sub hL)) separate).trans (four L (sub hL))
    have blue := (Finset.mem_filter.mp hL).2
    simpa only [Finset.offDiag_card] using (four_row_weights sum blue).2
  have three_count : (∑ L∈G, (if (L∩R).card=3 then (1:ℕ) else 0)) = C := by
    change _ = (G.filter (fun L => (L∩R).card=3)).card
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have equality : 2*redPairsUsed G R+5*mixedPairsUsed G R B = 24*G.card+3*C := by
    calc
      _ = ∑ L∈G, (2*(L∩R).offDiag.card+5*((L∩R).card*(L∩B).card)) := by
        simp only [redPairsUsed,mixedPairsUsed, Finset.sum_add_distrib, ←Finset.mul_sum]
      _ = ∑ L∈G, (24+3*(if (L∩R).card=3 then 1 else 0)) :=
        Finset.sum_congr rfl fun _ h => at_line h
      _ = _ := by
        rw [Finset.sum_add_distrib, ←Finset.mul_sum, three_count]
        simp [Nat.mul_comm]
  have red_cap : redPairsUsed G R ≤ R.offDiag.card := red_pair_budget uniqueness R
  have mixed_cap : mixedPairsUsed G R B ≤ R.card*B.card := mixed_pair_budget uniqueness R B separate
  change 24*G.card+3*C+2*(R.offDiag.card-redPairsUsed G R)
      +5*(R.card*B.card-mixedPairsUsed G R B) = 2*R.offDiag.card+5*(R.card*B.card)
  omega

theorem two_colour_bounds {F : Finset (Finset α)} {R B : Finset α}
    (unique : UniquePairLines F) (separate : Disjoint R B)
    (inside : ∀ L∈F, L⊆R∪B) (four : ∀ L∈F, L.card=4) :
    let G := sparseBlueLines F B
    2*G.card ≤ R.offDiag.card ∧ 24*G.card ≤ 2*R.offDiag.card+5*(R.card*B.card) := by
  intro G
  have sub : G⊆F := Finset.filter_subset _ _
  have uniqueness : UniquePairLines G := fun L hL M hM ne => unique L (sub hL) M (sub hM) ne
  have each {L : Finset α} (hL : L∈G) : 2≤(L∩R).offDiag.card := by
    have sum := (colour_partition (inside L (sub hL)) separate).trans (four L (sub hL))
    have blue := (Finset.mem_filter.mp hL).2
    simpa only [Finset.offDiag_card] using (four_row_weights sum blue).1
  constructor
  · have extra : (∑ L∈G, (2:ℕ)) ≤ ∑ L∈G, (L∩R).offDiag.card := Finset.sum_le_sum fun _ h => each h
    simp only [Finset.sum_const, nsmul_eq_mul] at extra
    have bound := extra.trans (red_pair_budget uniqueness R)
    change G.card*2 ≤ R.offDiag.card at bound
    omega
  · have eq := exact_colour_deficit unique separate inside four
    dsimp only at eq
    change 24*(sparseBlueLines F B).card≤_
    omega

end Erdos101ColourConcentration

#print axioms Erdos101ColourConcentration.exact_colour_deficit
#print axioms Erdos101ColourConcentration.two_colour_bounds
