import ColourDeficit
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Finite and normalized thresholds for the size of the red set. -/

namespace Erdos101ColourConcentration

open Finset

theorem finite_red_threshold {r b g : ℝ} (r1 : 1≤r)
    (red : 2*g≤r*(r-1)) (mixed : 24*g≤2*r*(r-1)+5*r*b) :
    max ((1+Real.sqrt (1+8*g))/2)
        ((5*(r+b)-2-Real.sqrt ((5*(r+b)-2)^2-288*g))/6) ≤ r := by
  apply max_le
  · have room : 1+8*g ≤ (2*r-1)^2 := by nlinarith only [red]
    have monotone := (Real.sqrt_le_left (by linarith only [r1] : 0≤2*r-1)).mpr room
    linarith only [monotone]
  · have room : (5*(r+b)-2-6*r)^2 ≤ (5*(r+b)-2)^2-288*g := by
      nlinarith only [mixed]
    have root := Real.le_sqrt_of_sq_le room
    linarith only [root]

theorem normalized_red_threshold {c density : ℝ} (c0 : 0≤c)
    (red : density≤c^2/2) (mixed : density≤(5*c-3*c^2)/24) :
    max (Real.sqrt (2*density)) ((5-Real.sqrt (25-288*density))/6) ≤ c := by
  apply max_le
  · apply (Real.sqrt_le_left c0).mpr
    linarith only [red]
  · have room : (5-6*c)^2 ≤ 25-288*density := by nlinarith only [mixed]
    have root := Real.le_sqrt_of_sq_le room
    linarith only [root]

variable {α : Type*} [DecidableEq α]

def blueRichLines (F : Finset (Finset α)) (B : Finset α) : Finset (Finset α) :=
  F.filter (fun L => 3≤(L∩B).card)

theorem two_colours_partition (F : Finset (Finset α)) (B : Finset α) :
    (sparseBlueLines F B).card + (blueRichLines F B).card = F.card := by
  have complementary : F.filter (fun L => ¬ (L∩B).card≤2) = blueRichLines F B := by
    ext L
    simp only [blueRichLines, Finset.mem_filter]
    constructor
    · rintro ⟨h, hnot⟩
      exact ⟨h, by omega⟩
    · rintro ⟨h, large⟩
      exact ⟨h, by omega⟩
  unfold sparseBlueLines
  rw [← complementary]
  exact Finset.card_filter_add_card_filter_not (s:=F) (fun L => (L∩B).card≤2)

theorem concentration_threshold {F : Finset (Finset α)} {R B : Finset α}
    (unique : UniquePairLines F) (separate : Disjoint R B)
    (inside : ∀ L∈F, L⊆R∪B) (four : ∀ L∈F, L.card=4)
    (n_pos : 0<R.card+B.card) {δ τ : ℝ}
    (rich : δ*((R.card:ℝ)+(B.card:ℝ))^2 ≤ (F.card:ℝ))
    (blue : ((blueRichLines F B).card:ℝ) ≤ τ*((R.card:ℝ)+(B.card:ℝ))^2) :
    max (Real.sqrt (2*(δ-τ))) ((5-Real.sqrt (25-288*(δ-τ)))/6)
      ≤ (R.card:ℝ)/((R.card:ℝ)+(B.card:ℝ)) := by
  let r : ℝ := R.card
  let b : ℝ := B.card
  let n := r+b
  let c := r/n
  let G := sparseBlueLines F B
  let g : ℝ := G.card
  have r_nonneg : 0≤r := Nat.cast_nonneg _
  have n_positive : 0<n := by
    dsimp [n,r,b]
    exact_mod_cast n_pos
  have nsq : 0<n^2 := sq_pos_of_pos n_positive
  have c0 := div_nonneg r_nonneg n_positive.le
  have parts : g+((blueRichLines F B).card:ℝ) = (F.card:ℝ) := by
    dsimp [g,G]
    exact_mod_cast two_colours_partition F B
  have density : (δ-τ)*n^2 ≤ g := by
    change δ*n^2≤_ at rich
    change _≤τ*n^2 at blue
    nlinarith only [parts, rich, blue]
  have data := two_colour_bounds unique separate inside four
  change 2*G.card≤R.offDiag.card ∧ 24*G.card≤2*R.offDiag.card+5*(R.card*B.card) at data
  have red_pair_cap : (R.offDiag.card:ℝ) ≤ r^2 := by
    have small : R.offDiag.card ≤ R.card*R.card := by
      rw [Finset.offDiag_card]
      exact Nat.sub_le _ _
    dsimp [r]
    rw [pow_two]
    exact_mod_cast small
  have first : 2*g≤(R.offDiag.card:ℝ) := by dsimp [g]; exact_mod_cast data.1
  have second : 24*g≤2*(R.offDiag.card:ℝ)+5*(r*b) := by
    dsimp [g,r,b]
    exact_mod_cast data.2
  have square : c^2=r^2/n^2 := by simp [c,div_pow]
  have quadratic : (5*c-3*c^2)=(2*r^2+5*r*b)/n^2 := by
    rw [square]
    dsimp [c,n]
    field_simp [show r+b≠0 from n_positive.ne']
    ring
  apply normalized_red_threshold c0
  · have upper : 2*(δ-τ)≤r^2/n^2 := (le_div_iff₀ nsq).mpr (by
      nlinarith only [density,first,red_pair_cap])
    rw [square]
    linarith only [upper]
  · have upper : 24*(δ-τ)≤(2*r^2+5*r*b)/n^2 := (le_div_iff₀ nsq).mpr (by
      nlinarith only [density,second,red_pair_cap])
    rw [quadratic]
    linarith only [upper]


theorem finite_concentration_threshold {F : Finset (Finset α)} {R B : Finset α}
    (unique : UniquePairLines F) (separate : Disjoint R B)
    (inside : ∀ L∈F, L⊆R∪B) (four : ∀ L∈F, L.card=4)
    (one_line : 0<(sparseBlueLines F B).card) :
    let r : ℝ := R.card
    let b : ℝ := B.card
    let g : ℝ := (sparseBlueLines F B).card
    max ((1+Real.sqrt (1+8*g))/2)
        ((5*(r+b)-2-Real.sqrt ((5*(r+b)-2)^2-288*g))/6) ≤ r := by
  intro r b g
  have bounds := two_colour_bounds unique separate inside four
  have positive : 0<R.card := by
    by_contra! zero
    have z : R.card=0 := by omega
    have red := bounds.1
    rw [Finset.offDiag_card, z] at red
    omega
  have r_one : 1≤r := by
    dsimp [r]
    exact_mod_cast (show 1≤R.card from positive)
  have pair_square : R.card≤R.card*R.card := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left R.card (show 1≤R.card from positive)
  have off_diagonal : (R.offDiag.card:ℝ)=r*(r-1) := by
    rw [Finset.offDiag_card, Nat.cast_sub pair_square, Nat.cast_mul]
    dsimp [r]
    ring
  have red : 2*g ≤ (R.offDiag.card:ℝ) := by dsimp [g]; exact_mod_cast bounds.1
  have mixed : 24*g ≤ 2*(R.offDiag.card:ℝ)+5*(r*b) := by
    dsimp [g,r,b]
    exact_mod_cast bounds.2
  rw [off_diagonal] at red mixed
  exact finite_red_threshold r_one red (by simpa only [mul_assoc] using mixed)

end Erdos101ColourConcentration

#print axioms Erdos101ColourConcentration.finite_red_threshold
#print axioms Erdos101ColourConcentration.normalized_red_threshold
#print axioms Erdos101ColourConcentration.two_colours_partition
#print axioms Erdos101ColourConcentration.concentration_threshold

#print axioms Erdos101ColourConcentration.finite_concentration_threshold
