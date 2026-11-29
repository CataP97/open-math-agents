import HeavyRowGrowth
import LogAtom
import PatternGap
import Mathlib.Analysis.Complex.ExponentialBounds

/-! An explicit rational coefficient for every bounded coordinate alphabet. -/

namespace Erdos101FiniteAlphabet

open Finset Real Erdos101Entropy Erdos101Tensor
open private entropy_point_mass from UniformGap

def rowLimit (B : ℕ) : ℕ := max 1 (B ^ 2)

def mixingRounds (B : ℕ) : ℕ := Nat.log 2 B + 3

noncomputable def atomCutoff (M : ℕ) : ℝ := ((3 * (M : ℝ)) ^ 5)⁻¹

noncomputable def initialMass (M : ℕ) : ℝ := atomCutoff M / (2 * (M : ℝ))

noncomputable def entropyCoefficient (B : ℕ) : ℝ :=
  2 + massThreshold (initialMass (rowLimit B)) (mixingRounds B) / (2 * (rowLimit B : ℝ))

private theorem atomCutoff_bounds {M : ℕ} (hM : 1 ≤ M) :
    0 < atomCutoff M ∧ atomCutoff M ≤ 1 := by
  have m1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have base : (1 : ℝ) ≤ 3 * (M : ℝ) := by linarith
  have pos := zero_lt_one.trans_le base
  exact ⟨inv_pos.mpr (pow_pos pos 5), inv_le_one_of_one_le₀ (one_le_pow₀ base)⟩

private theorem initialMass_bounds {M : ℕ} (hM : 1 ≤ M) :
    0 < initialMass M ∧ initialMass M ≤ 1 := by
  have m1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have den : 0 < 2 * (M : ℝ) := by linarith
  have hb := atomCutoff_bounds hM
  refine ⟨div_pos hb.1 den, (div_le_iff₀ den).mpr ?_⟩
  linarith only [hb.2, m1]

private theorem atomCutoff_log {M : ℕ} (hM : 1 ≤ M) :
    log (atomCutoff M) ≤ -5 * (1 + log (M : ℝ)) := by
  have mp : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have h3 : (1 : ℝ) ≤ log 3 := by linarith only [Real.log_three_gt_d9]
  rw [atomCutoff, log_inv, log_pow, log_mul (by norm_num) mp.ne']
  norm_num
  linarith only [h3]

private theorem enough_rounds (B : ℕ) : 3 * B < 2 ^ mixingRounds B := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) B
  have eq : (2 : ℕ) ^ mixingRounds B = 4 * 2 ^ (Nat.log 2 B + 1) := by
    unfold mixingRounds
    rw [show Nat.log 2 B + 3 = (Nat.log 2 B + 1) + 2 by omega, pow_add]
    simp [Nat.mul_comm]
  rw [eq]
  omega

theorem mixingRounds_power_bounds {B : ℕ} (hB : B ≠ 0) :
    3 * B < 2 ^ mixingRounds B ∧ (2 : ℕ) ^ mixingRounds B ≤ 8 * B := by
  refine ⟨enough_rounds B, ?_⟩
  unfold mixingRounds
  rw [pow_add]
  simpa [Nat.mul_comm] using Nat.mul_le_mul_left 8 (Nat.pow_log_le_self 2 hB)

theorem entropyCoefficient_bounds (B : ℕ) :
    2 < entropyCoefficient B ∧ entropyCoefficient B ≤ 5 / 2 := by
  have hM : 1 ≤ rowLimit B := le_max_left _ _
  have m1 : (1 : ℝ) ≤ rowLimit B := by exact_mod_cast hM
  obtain ⟨sp, s1⟩ := initialMass_bounds hM
  have scale := massThreshold_range sp s1 (mixingRounds B)
  have den : 0 < 2 * (rowLimit B : ℝ) := by linarith
  have pos := div_pos scale.1 den
  have cap : massThreshold (initialMass (rowLimit B)) (mixingRounds B) /
      (2 * (rowLimit B : ℝ)) ≤ 1 / 2 := by
    apply (div_le_iff₀ den).mpr
    linarith only [m1, scale.2]
  unfold entropyCoefficient
  constructor <;> linarith only [pos, cap]

private theorem heavy_atom_of_mass {E : Type*} [Fintype E] (p : E → ℝ)
    {F : Finset E} {M : ℕ} (hM : 1 ≤ M) (card : F.card ≤ M)
    (mass : atomCutoff M ≤ ∑ e ∈ F, p e) :
    ∃ e ∈ F, initialMass M ≤ p e := by
  classical
  by_contra! small
  have bound := sum_le_sum (s := F) (fun e he => (small e he).le)
  rw [sum_const, nsmul_eq_mul] at bound
  have cs : (F.card : ℝ) ≤ M := by exact_mod_cast card
  have mpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have tail := (mul_le_mul_of_nonneg_right cs (initialMass_bounds hM).1.le)
  have eq : (M : ℝ) * initialMass M = atomCutoff M / 2 := by
    unfold initialMass
    field_simp [mpos.ne']
  rw [eq] at tail
  have ep := (atomCutoff_bounds hM).1
  linarith only [bound, tail, mass, ep]

set_option maxHeartbeats 700000 in
theorem effective_alphabet_entropy (B : ℕ) (R : Finset (Fin 4 → Fin B))
    (real : RealizableRelation R) : RelationEntropy (entropyCoefficient B) R := by
  classical
  obtain ⟨t, value, t_inj, _, _, rows, row_inj⟩ := real
  let symbol (e : R) := e.1
  let M := rowLimit B
  have m1 : 1 ≤ M := le_max_left _ _
  have m1R : (1 : ℝ) ≤ M := by exact_mod_cast m1
  have denpos : 0 < 2 * (M : ℝ) := by linarith
  have pair_inj (i j : Fin 4) (ij : i ≠ j) :
      Function.Injective (fun e : R => (symbol e i, symbol e j)) := by
    intro x y eq
    exact row_inj (affine_row_pair_injective t_inj (rows x) (rows y) ij
      (congrArg value (congrArg Prod.fst eq)) (congrArg value (congrArg Prod.snd eq)))
  have card : Fintype.card R ≤ M := by
    have bound := Fintype.card_le_of_injective (fun e : R => (symbol e 0, symbol e 1))
      (pair_inj 0 1 (by decide))
    have cap : B ^ 2 ≤ M := le_max_right _ _
    simpa [pow_two] using bound.trans (show Fintype.card (Fin B × Fin B) ≤ M by simpa [pow_two] using cap)
  have cardR : (Fintype.card R : ℝ) ≤ M := by exact_mod_cast card
  intro p hp total
  by_cases near : ∃ e : R, 1 - p e < atomCutoff M
  · obtain ⟨e, he⟩ := near
    rcases (sub_nonneg.mpr (law_at_most_one p hp total e)).eq_or_lt with zero | pos
    · rw [entropy_point_mass p hp total (by linarith only [zero]), mul_zero]
      exact sum_nonneg fun i _ =>
        entropy_nonnegative _ (push_nonneg _ _ hp) ((push_total _ _).trans total)
    have pos' : 0 < 1 - p e := pos
    have close := (log_le_log pos' he.le).trans (atomCutoff_log m1)
    have cond : 5 * (1 + log (M : ℝ)) ≤ -log (1 - p e) := by linarith only [close]
    exact (mul_le_mul_of_nonneg_right (entropyCoefficient_bounds B).2
      (entropy_nonnegative p hp total)).trans
      (entropy_gap_near_atom_log symbol pair_inj p hp total e m1R cardR pos' cond)
  · have far (e : R) : atomCutoff M ≤ 1 - p e :=
      le_of_not_gt (fun h => near ⟨e,h⟩)
    have start := heavy_atom_of_mass p (F := univ) m1 (by simpa using card)
      (by rw [total]; exact (atomCutoff_bounds m1).2)
    obtain ⟨x, _, hx⟩ := start
    have leave := heavy_atom_of_mass p (F := univ.erase x) m1
      ((card_le_univ _).trans card) (by rw [erase_total p total x]; exact far x)
    obtain ⟨y, hy, hyMass⟩ := leave
    obtain ⟨sp, s1⟩ := initialMass_bounds m1
    have steps : 3 * Fintype.card (Fin B) < 2 ^ mixingRounds B := by
      simpa using enough_rounds B
    have gap := threshold_entropy_gap symbol value t t_inj rows row_inj p hp total sp s1
      ⟨y, x, (mem_erase.mp hy).1, hyMass, hx⟩ (mixingRounds B) steps
    let D := massThreshold (initialMass M) (mixingRounds B)
    have dp : 0 < D := (massThreshold_range sp s1 _).1
    have eBound := (entropy_le_card p hp).trans cardR
    have scale := mul_le_mul_of_nonneg_left eBound (div_nonneg dp.le denpos.le)
    have half : D / (2 * (M : ℝ)) * (M : ℝ) = D / 2 := by
      have m0 : (M : ℝ) ≠ 0 := (zero_lt_one.trans_le m1R).ne'
      field_simp [m0]
    rw [half] at scale
    change (2 + D / (2 * (M : ℝ))) * entropy p ≤ _
    rw [add_mul]
    change D ≤ (∑ i, entropy (push (fun e => symbol e i) p)) - 2 * entropy p at gap
    linarith only [scale, gap, dp]

theorem effective_alphabet_form (B : ℕ) :
    ∀ R : Finset (Fin 4 → Fin B), RealizableRelation R →
      ∀ f : Fin 4 → Fin B → ℝ, (∀ i a, 0 ≤ f i a) →
        form (fun (x : R) i => x.1 i) f ≤ ∏ i, ell (entropyCoefficient B) (f i) := by
  intro R h
  have rp := (entropyCoefficient_bounds B).1
  exact of_entropy (fun (x : R) i => x.1 i) (by linarith) (effective_alphabet_entropy B R h)

#print axioms Erdos101FiniteAlphabet.entropyCoefficient_bounds
#print axioms Erdos101FiniteAlphabet.mixingRounds_power_bounds
#print axioms Erdos101FiniteAlphabet.effective_alphabet_entropy
#print axioms Erdos101FiniteAlphabet.effective_alphabet_form

end Erdos101FiniteAlphabet
