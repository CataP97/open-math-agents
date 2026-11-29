import MixedValueGrowth
import JointEntropy

/-! A small entropy deficit forces rapid growth across mass thresholds. -/

namespace Erdos101FiniteAlphabet

open Finset Real Erdos101Entropy

noncomputable def heavyRows {E A : Type*} [Fintype E] (symbol : E → Fin 4 → A)
    (value : A → ℝ) (p : E → ℝ) (mass : ℝ) : Finset (Fin 4 → ℝ) := by
  classical
  exact (univ.filter (fun e => mass ≤ p e)).image (fun e i => value (symbol e i))

theorem mem_heavyRows {E A : Type*} [Fintype E] {symbol : E → Fin 4 → A}
    {value : A → ℝ} {p : E → ℝ} {mass : ℝ} {row : Fin 4 → ℝ} :
    row ∈ heavyRows symbol value p mass ↔
      ∃ e, mass ≤ p e ∧ (fun i => value (symbol e i)) = row := by
  classical
  simp [heavyRows, mem_image, mem_filter]

theorem heavy_rows_card_limit {E A : Type*} [Fintype E] [Fintype A]
    (symbol : E → Fin 4 → A) (value : A → ℝ) (p : E → ℝ) (mass : ℝ) (i : Fin 4) :
    (values (heavyRows symbol value p mass) i).card ≤ Fintype.card A := by
  classical
  have h : values (heavyRows symbol value p mass) i ⊆ (univ : Finset A).image value := by
    intro a ha
    obtain ⟨row, hrow, rfl⟩ := mem_image.mp ha
    obtain ⟨e, _, rfl⟩ := mem_heavyRows.mp hrow
    exact mem_image_of_mem value (mem_univ (symbol e i))
  exact (card_le_card h).trans (card_image_le.trans_eq card_univ)

theorem heavy_rows_complete_pair {E A : Type*} [Fintype E] [Fintype A] [DecidableEq A]
    (symbol : E → Fin 4 → A) (value : A → ℝ)
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) (total : ∑ e, p e = 1)
    {i j : Fin 4} (inj : Function.Injective (fun e => (symbol e i, symbol e j)))
    {τ : ℝ} (τpos : 0 ≤ τ)
    (small : entropy (push (fun e => symbol e i) p) +
      entropy (push (fun e => symbol e j) p) - entropy p < τ ^ 2 / 4) :
    Crosses (heavyRows symbol value p τ) (heavyRows symbol value p (τ ^ 2 / 4)) i j := by
  classical
  intro a ha b hb
  obtain ⟨x, hx, xe⟩ := mem_image.mp ha
  obtain ⟨y, hy, ye⟩ := mem_image.mp hb
  obtain ⟨u, hu, rfl⟩ := mem_heavyRows.mp hx
  obtain ⟨v, hv, rfl⟩ := mem_heavyRows.mp hy
  let pair (e : E) := (symbol e i, symbol e j)
  let key := (symbol u i, symbol v j)
  have many_left := hu.trans (push_at_least (fun e => symbol e i) p hp u)
  have many_right := hv.trans (push_at_least (fun e => symbol e j) p hp v)
  have prod_mass : τ ^ 2 ≤ push (fun e => symbol e i) p key.1 *
      push (fun e => symbol e j) p key.2 := by
    rw [pow_two]
    exact mul_le_mul many_left many_right τpos (τpos.trans many_left)
  have mass : τ ^ 2 / 4 ≤
      (push (fun e => symbol e i) p key.1 * push (fun e => symbol e j) p key.2) / 4 :=
    div_le_div_of_nonneg_right prod_mass (by norm_num)
  have enough : τ ^ 2 / 4 ≤ push pair p key := by
    by_contra! rare
    have hq := (quantitative_pair_entropy (fun e => symbol e i) (fun e => symbol e j)
      inj p hp total).2.2 key.1 key.2 (rare.le.trans mass)
    exact (not_le_of_gt small) (mass.trans hq)
  have exists_source : ∃ e, pair e = key := by
    by_contra! absent
    have hz : push pair p key = 0 := by simp [push, absent]
    have hThreshold : 0 < τ ^ 2 / 4 := by
      have hle := (pair_entropy (fun e => symbol e i) (fun e => symbol e j) inj p hp total).1
      linarith only [small, hle]
    exact (not_le_of_gt hThreshold) (hz ▸ enough)
  obtain ⟨w, hw⟩ := exists_source
  have hwHeavy : τ ^ 2 / 4 ≤ p w := by
    rwa [← hw, push_at_of_injective pair inj p w] at enough
  have eqi : symbol w i = symbol u i := congrArg Prod.fst hw
  have eqj : symbol w j = symbol v j := congrArg Prod.snd hw
  exact ⟨fun k => value (symbol w k), mem_heavyRows.mpr ⟨w, hwHeavy, rfl⟩,
    (congrArg value eqi).trans xe, (congrArg value eqj).trans ye⟩

noncomputable def massThreshold (start : ℝ) : ℕ → ℝ
  | 0 => start
  | n + 1 => (massThreshold start n) ^ 2 / 4

theorem massThreshold_closed_form (start : ℝ) (n : ℕ) :
    massThreshold start n = 4 * (start / 4) ^ ((2 : ℕ) ^ n) := by
  induction n with
  | zero =>
    norm_num [massThreshold]
    ring
  | succ n ih =>
    rw [massThreshold, ih, show (2 : ℕ) ^ (n+1) = (2 : ℕ) ^ n * 2 from pow_succ _ _,
      pow_mul]
    ring

theorem massThreshold_range {start : ℝ} (hp : 0 < start) (h1 : start ≤ 1) (n : ℕ) :
    0 < massThreshold start n ∧ massThreshold start n ≤ 1 := by
  induction n with
  | zero => exact ⟨hp, h1⟩
  | succ n ih =>
    change 0 < (massThreshold start n) ^ 2 / 4 ∧ (massThreshold start n) ^ 2 / 4 ≤ 1
    refine ⟨div_pos (pow_pos ih.1 2) (by norm_num), ?_⟩
    have le := mul_le_mul_of_nonneg_right ih.2 ih.1.le
    nlinarith only [le, ih.2]

theorem massThreshold_antitone {start : ℝ} (hp : 0 < start) (h1 : start ≤ 1) :
    Antitone (massThreshold start) := by
  apply antitone_nat_of_succ_le
  intro n
  have range := massThreshold_range hp h1 n
  have le := mul_le_mul_of_nonneg_right range.2 range.1.le
  change (massThreshold start n) ^ 2 / 4 ≤ massThreshold start n
  nlinarith only [le, range.1]

theorem threshold_entropy_gap {E A : Type*} [Fintype E] [Fintype A] [DecidableEq A]
    (symbol : E → Fin 4 → A) (value : A → ℝ) (t : Fin 4 → ℝ)
    (t_inj : Function.Injective t) (rows : ∀ e, AffineRow t (fun i => value (symbol e i)))
    (row_inj : Function.Injective (fun e i => value (symbol e i)))
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) (total : ∑ e, p e = 1)
    {start : ℝ} (sp : 0 < start) (s1 : start ≤ 1)
    (many : ∃ e f, e ≠ f ∧ start ≤ p e ∧ start ≤ p f)
    (N : ℕ) (steps : 3 * Fintype.card A < 2 ^ N) :
    massThreshold start N ≤ (∑ i, entropy (push (fun e => symbol e i) p)) - 2 * entropy p := by
  classical
  let H (i : Fin 4) := entropy (push (fun e => symbol e i) p)
  let R (n : ℕ) := heavyRows symbol value p (massThreshold start n)
  have Rrows (n : ℕ) (z : Fin 4 → ℝ) (hz : z ∈ R n) : AffineRow t z := by
    obtain ⟨e, _, rfl⟩ := mem_heavyRows.mp hz
    exact rows e
  have pair_inj (i j : Fin 4) (ij : i ≠ j) :
      Function.Injective (fun e => (symbol e i, symbol e j)) := by
    intro x y eq
    exact row_inj (affine_row_pair_injective t_inj (rows x) (rows y) ij
      (congrArg value (congrArg Prod.fst eq)) (congrArg value (congrArg Prod.snd eq)))
  have pair (i j : Fin 4) (ij : i ≠ j) : entropy p ≤ H i + H j :=
    (pair_entropy _ _ (pair_inj i j ij) p hp total).1
  have sum : (∑ i, H i) = H 0 + H 1 + H 2 + H 3 := by
    simp [Fin.sum_univ_succ, add_assoc]
  obtain ⟨e, f, different, es, fs⟩ := many
  have me (n : ℕ) : (fun i => value (symbol e i)) ∈ R n :=
    mem_heavyRows.mpr ⟨e, (massThreshold_antitone sp s1 (Nat.zero_le n)).trans es, rfl⟩
  have nf (n : ℕ) : (R n).Nonempty := ⟨_, me n⟩
  have mf : (fun i => value (symbol f i)) ∈ R 0 := mem_heavyRows.mpr ⟨f, fs, rfl⟩
  have start_many : 1 < (R 0).card :=
    one_lt_card.mpr ⟨_, me 0, _, mf, fun eq => different (row_inj eq)⟩
  by_contra! gap
  change (∑ i, H i) - 2 * entropy p < massThreshold start N at gap
  rw [sum] at gap
  have lower : ∀ n ≤ N, 2 ^ n ≤ coordinateExcess (R n) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact coordinate_excess_positive (Rrows 0) t_inj start_many
    | succ n ih =>
      intro hn
      have bound := ih (Nat.le_of_succ_le hn)
      have small := gap.trans_le (massThreshold_antitone sp s1 hn)
      change H 0 + H 1 + H 2 + H 3 - 2 * entropy p <
        (massThreshold start n) ^ 2 / 4 at small
      have entire : Crosses (R n) (R (n+1)) 0 1 ∧ Crosses (R n) (R (n+1)) 0 3 ∧
          Crosses (R n) (R (n+1)) 1 3 := by
        have τ := (massThreshold_range sp s1 n).1.le
        refine ⟨heavy_rows_complete_pair symbol value p hp total (pair_inj 0 1 (by decide)) τ ?_,
          heavy_rows_complete_pair symbol value p hp total (pair_inj 0 3 (by decide)) τ ?_,
          heavy_rows_complete_pair symbol value p hp total (pair_inj 1 3 (by decide)) τ ?_⟩
        · have hc := pair 2 3 (by decide)
          change H 0 + H 1 - entropy p < (massThreshold start n) ^ 2 / 4
          linarith only [small, hc]
        · have hc := pair 1 2 (by decide)
          change H 0 + H 3 - entropy p < (massThreshold start n) ^ 2 / 4
          linarith only [small, hc]
        · have hc := pair 0 2 (by decide)
          change H 1 + H 3 - entropy p < (massThreshold start n) ^ 2 / 4
          linarith only [small, hc]
      rw [pow_succ']
      exact (Nat.mul_le_mul_left 2 bound).trans
        (coordinate_excess_doubles (nf n) (Rrows _) t_inj entire)
  have c0 := heavy_rows_card_limit symbol value p (massThreshold start N) 0
  have c1 := heavy_rows_card_limit symbol value p (massThreshold start N) 1
  have c3 := heavy_rows_card_limit symbol value p (massThreshold start N) 3
  have limited : coordinateExcess (R N) ≤ 3 * Fintype.card A := by
    unfold coordinateExcess
    change ((values (R N) 0).card - 1) + ((values (R N) 1).card - 1) +
      ((values (R N) 3).card - 1) ≤ _
    change (values (R N) 0).card ≤ _ at c0
    change (values (R N) 1).card ≤ _ at c1
    change (values (R N) 3).card ≤ _ at c3
    omega
  exact (not_lt_of_ge ((lower N le_rfl).trans limited)) steps

#print axioms Erdos101FiniteAlphabet.heavy_rows_complete_pair
#print axioms Erdos101FiniteAlphabet.massThreshold_range
#print axioms Erdos101FiniteAlphabet.massThreshold_closed_form
#print axioms Erdos101FiniteAlphabet.threshold_entropy_gap

end Erdos101FiniteAlphabet
