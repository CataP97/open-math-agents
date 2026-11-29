import AtomEscape
import EffectiveEntropy
import GeometricTransfer

/-! A logarithmic alphabet dependence in the entropy coefficient for affine rows. -/

namespace Erdos101FiniteAlphabet

open Finset Real Erdos101Entropy Erdos101Tensor Erdos101FourAlphabet Erdos101SignEntropy
open scoped Classical
open private entropy_point_mass from UniformGap

theorem entropy_le_log_cap {E : Type*} [Fintype E] (p : E → ℝ)
    (hp : ∀ e, 0 ≤ p e) (total : ∑ e, p e = 1)
    {M : ℝ} (m1 : 1 ≤ M) (card : (Fintype.card E : ℝ) ≤ M) :
    entropy p ≤ log M := by
  have Mp : 0 < M := zero_lt_one.trans_le m1
  have ref : 0 < M⁻¹ := inv_pos.mpr Mp
  have each (e : E) : negMulLog (p e) ≤ p e*log M + M⁻¹-p e := by
    have h := cell_nonnegative (hp e) ref.le (fun _ => ref)
    rw [cellGap, log_inv] at h
    rw [negMulLog_eq_neg]
    nlinarith only [h]
  have sum := Finset.sum_le_sum (s:=univ) (fun e _ => each e)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ←Finset.sum_mul,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, total, one_mul] at sum
  have frac : (Fintype.card E : ℝ)*M⁻¹ ≤ 1 := by
    rw [←div_eq_mul_inv]
    exact (div_le_iff₀ Mp).mpr (by simpa only [one_mul] using card)
  rw [entropy_sum]
  linarith only [sum, frac]

noncomputable def logarithmicCoefficient (B : ℕ) : ℝ :=
  2 + 1/(10000*(1+log (rowLimit B : ℝ)))

theorem logarithmicCoefficient_bounds (B : ℕ) :
    2 < logarithmicCoefficient B ∧ logarithmicCoefficient B ≤ 5/2 := by
  have m1 : (1:ℝ) ≤ rowLimit B := by
    exact_mod_cast (show 1 ≤ rowLimit B from le_max_left _ _)
  have nonneg : 0 ≤ log (rowLimit B : ℝ) := log_nonneg m1
  have den : 0 < 10000*(1+log (rowLimit B : ℝ)) := by linarith
  have gain := div_pos (by norm_num : (0:ℝ)<1) den
  have cap : 1/(10000*(1+log (rowLimit B : ℝ))) ≤ 1/2 :=
    (div_le_iff₀ den).mpr (by linarith only [nonneg])
  unfold logarithmicCoefficient
  constructor <;> linarith only [gain, cap]

set_option maxHeartbeats 700000 in
theorem logarithmic_alphabet_entropy (B : ℕ) (R : Finset (Fin 4 → Fin B))
    (real : RealizableRelation R) : RelationEntropy (logarithmicCoefficient B) R := by
  obtain ⟨t, value, t_inj, _, _, rows, row_inj⟩ := real
  let symbol (e : R) := e.1
  let M := rowLimit B
  have m1 : 1 ≤ M := le_max_left _ _
  have m1R : (1:ℝ) ≤ M := by exact_mod_cast m1
  have mlog : 0 ≤ log (M:ℝ) := log_nonneg m1R
  let L : ℝ := 1 + log (M:ℝ)
  have Lpos : 0 < L := by dsimp [L]; linarith only [mlog]
  have Dpos : 0 < 10000*L := by positivity
  have pair_inj (i j : Fin 4) (ij : i ≠ j) :
      Function.Injective (fun e : R => (symbol e i, symbol e j)) := by
    intro x y eq
    exact row_inj (affine_row_pair_injective t_inj (rows x) (rows y) ij
      (congrArg value (congrArg Prod.fst eq)) (congrArg value (congrArg Prod.snd eq)))
  have card : Fintype.card R ≤ M := by
    have raw := Fintype.card_le_of_injective (fun e : R => (symbol e 0,symbol e 1))
      (pair_inj 0 1 (by decide))
    have cap : B^2 ≤ M := le_max_right _ _
    simpa [pow_two] using raw.trans (show Fintype.card (Fin B × Fin B) ≤ M by simpa [pow_two] using cap)
  have cardR : (Fintype.card R : ℝ) ≤ M := by exact_mod_cast card
  intro p hp total
  have hnon := entropy_nonnegative p hp total
  by_cases near : ∃ x : R, 1-p x < 1/8
  · obtain ⟨x, hx⟩ := near
    let u := 1-p x
    obtain z | up := (sub_nonneg.mpr (law_at_most_one p hp total x)).eq_or_lt
    · rw [entropy_point_mass p hp total (by linarith only [z]), mul_zero]
      exact Finset.sum_nonneg fun i _ =>
        entropy_nonnegative _ (push_nonneg _ _ hp) ((push_total _ _).trans total)
    have up' : 0 < u := up
    by_cases very : 5*L ≤ -log u
    · exact (mul_le_mul_of_nonneg_right (logarithmicCoefficient_bounds B).2 hnon).trans
        (entropy_gap_near_atom_log symbol pair_inj p hp total x m1R cardR up very)
    have upper : entropy p ≤ u*(6*L) :=
      (entropy_upper_near_atom_log p x hp total m1R cardR up).trans
        (mul_le_mul_of_nonneg_left (by change -log u+L ≤ 6*L; linarith only [lt_of_not_ge very]) up'.le)
    have scale : 1/(10000*L)*entropy p ≤ u/24 := by
      rw [div_mul_eq_mul_div, one_mul]
      apply (div_le_iff₀ Dpos).mpr
      exact upper.trans (by nlinarith only [mul_nonneg up'.le Lpos.le])
    have raw_gain := near_entropy_gain symbol pair_inj p hp total x
    change u/6-u^2 ≤ _ at raw_gain
    have hs := mul_le_mul_of_nonneg_right hx.le up'.le
    change u*u ≤ (1/8)*u at hs
    have gain : u/24 ≤ (∑ i, entropy (push (fun e => symbol e i) p))-2*entropy p := by
      nlinarith only [hs, raw_gain]
    change (2+1/(10000*L))*entropy p ≤ _
    rw [add_mul]
    linarith only [scale, gain]
  · have far (x : R) : 1/8 ≤ 1-p x := le_of_not_gt (fun hx => near ⟨x,hx⟩)
    have gain := (by norm_num : (1/9216:ℝ) ≤ (1/8)^2/144).trans
      (far_entropy_gain symbol value t_inj rows row_inj pair_inj p hp total (by norm_num) far)
    have ent := entropy_le_log_cap p hp total m1R cardR
    have scale : 1/(10000*L)*entropy p ≤ 1/9216 := by
      rw [div_mul_eq_mul_div, one_mul]
      apply (div_le_iff₀ Dpos).mpr
      dsimp [L]
      linarith only [ent, mlog]
    change (2+1/(10000*L))*entropy p ≤ _
    rw [add_mul]
    linarith only [scale, gain]

theorem logarithmic_alphabet_form (B : ℕ) :
    ∀ R : Finset (Fin 4 → Fin B), RealizableRelation R →
      ∀ f : Fin 4 → Fin B → ℝ, (∀ i a, 0 ≤ f i a) →
        form (fun (x : R) i => x.1 i) f ≤ ∏ i, ell (logarithmicCoefficient B) (f i) := by
  intro R h
  have rp := (logarithmicCoefficient_bounds B).1
  exact of_entropy (fun (x : R) i => x.1 i) (by linarith) (logarithmic_alphabet_entropy B R h)

noncomputable def logarithmicLineExponent (B : ℕ) : ℝ := tupleExponent (logarithmicCoefficient B)

noncomputable def logarithmicLineConstant (B : ℕ) : ℝ := tupleConstant B (logarithmicCoefficient B)

theorem logarithmic_bounded_alphabet_lines (B : ℕ) :
    1 < logarithmicLineExponent B ∧ logarithmicLineExponent B < 2 ∧
      0 < logarithmicLineConstant B ∧
      ∀ (d : ℕ) (S : Finset (Fin d → ℝ)) (T : Finset (Set (Fin d → ℝ))),
        (∀ j, (S.image (fun p => p j)).card ≤ B) →
        (∀ L ∈ T, ∃ a v : Fin d → ℝ, v ≠ 0 ∧ L = Set.range (pointAt a v)) →
        (∀ L ∈ T, 4 ≤ (S.filter (fun p => p ∈ L)).card) →
        (T.card : ℝ) ≤ logarithmicLineConstant B * (S.card : ℝ)^logarithmicLineExponent B := by
  obtain ⟨low, high⟩ := logarithmicCoefficient_bounds B
  obtain ⟨lg, sm, pos, bound⟩ := oriented_tuples_power_from_form B low high (logarithmic_alphabet_form B)
  exact ⟨lg, sm, pos, affine_lines_from_tuple_count bound⟩

#print axioms Erdos101FiniteAlphabet.entropy_le_log_cap
#print axioms Erdos101FiniteAlphabet.logarithmicCoefficient_bounds
#print axioms Erdos101FiniteAlphabet.logarithmic_alphabet_entropy
#print axioms Erdos101FiniteAlphabet.logarithmic_alphabet_form
#print axioms Erdos101FiniteAlphabet.logarithmic_bounded_alphabet_lines

end Erdos101FiniteAlphabet
