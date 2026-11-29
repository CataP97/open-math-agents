import NearAtom
import StrictEntropy

/-! A fixed finite affine relation has a uniform strict entropy margin. -/
namespace Erdos101FiniteAlphabet

open Finset Real Erdos101Entropy

theorem entropy_continuous {E : Type*} [Fintype E] :
    Continuous (entropy : (E → ℝ) → ℝ) := by
  have eq : (entropy : (E → ℝ) → ℝ) = fun p => ∑ e, negMulLog (p e) :=
    funext entropy_sum
  rw [eq]
  exact continuous_finsetSum _ (fun e _ => continuous_negMulLog.comp (continuous_apply e))

theorem push_continuous {E A : Type*} [Fintype E] [DecidableEq A] (f : E → A) :
    Continuous (push f : (E → ℝ) → (A → ℝ)) := by
  apply continuous_pi
  intro a
  unfold push
  apply continuous_finsetSum
  intro e _
  by_cases yes : f e = a
  · simpa only [if_pos yes] using (continuous_apply e : Continuous (fun p : E → ℝ => p e))
  · simpa only [if_neg yes] using (continuous_const : Continuous (fun _ : E → ℝ => (0 : ℝ)))

private theorem entropy_point_mass {E : Type*} [Fintype E] (p : E → ℝ)
    (hp : ∀ e, 0 ≤ p e) (total : ∑ e, p e = 1) {x : E} (atom : p x = 1) :
    entropy p = 0 := by
  classical
  have tail := erase_total p total x
  rw [atom, sub_self] at tail
  rw [entropy_sum]
  apply Finset.sum_eq_zero
  intro e _
  by_cases same : e = x
  · subst e
    simp [atom]
  have e_mem := Finset.mem_erase.mpr ⟨same,Finset.mem_univ e⟩
  have ez := (Finset.single_le_sum (fun e _ => hp e) e_mem).trans_eq tail
  simp [le_antisymm ez (hp e)]

private theorem two_atoms_of_bounded {E : Type*} [Fintype E]
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) (total : ∑ e, p e = 1)
    {ε : ℝ} (eps : 0 < ε) (upper : ∀ e, p e ≤ 1 - ε) :
    ∃ e f, e ≠ f ∧ 0 < p e ∧ 0 < p f := by
  classical
  have exists_pos : ∃ e, 0 < p e := by
    by_contra! none
    have zero (e : E) : p e = 0 := le_antisymm (none e) (hp e)
    simp [zero] at total
  obtain ⟨e, ep⟩ := exists_pos
  by_contra absent
  have tails (f : E) (fm : f ∈ Finset.univ.erase e) : p f = 0 := by
    by_contra nz
    have fp := lt_of_le_of_ne (hp f) (fun eq => nz eq.symm)
    exact absent ⟨f, e, (Finset.mem_erase.mp fm).1, fp, ep⟩
  have sum := Finset.sum_eq_zero tails
  have tail_sum := erase_total p total e
  rw [sum] at tail_sum
  linarith only [tail_sum, upper e, eps]

theorem affine_entropy_uniform_gap {E A : Type*} [Fintype E] [Fintype A] [DecidableEq A]
    (symbol : E → Fin 4 → A) (value : A → ℝ) (t : Fin 4 → ℝ)
    (t_inj : Function.Injective t) (left : t 0 < t 1) (right : t 1 < t 3)
    (rows : ∀ e, AffineRow t (fun i => value (symbol e i)))
    (row_inj : Function.Injective (fun e i => value (symbol e i))) :
    ∃ r : ℝ, 2 < r ∧ r ≤ 5/2 ∧
      ∀ p : E → ℝ, (∀ e, 0 ≤ p e) → (∑ e, p e = 1) →
      r * entropy p ≤ ∑ i, entropy (push (fun e => symbol e i) p) := by
  classical
  let N : ℝ := Fintype.card E
  let eps := exp (-5 * (N+1))
  let deficit (p : E → ℝ) :=
    (∑ i, entropy (push (fun e => symbol e i) p)) - 2 * entropy p
  let far : Set (E → ℝ) := Set.Icc (0 : E → ℝ) (fun _ => 1 - eps) ∩
    {p | (∑ e, p e) = 1}
  have eps_pos : 0 < eps := exp_pos _
  have Npos : 0 ≤ N := Nat.cast_nonneg _
  have outer : IsCompact far := by
    apply isCompact_Icc.inter_right
    apply isClosed_eq _ continuous_const
    exact continuous_finsetSum _ (fun e _ => continuous_apply e)
  have continuous_deficit : Continuous deficit :=
    (continuous_finsetSum _ (fun i _ => entropy_continuous.comp (push_continuous (fun e => symbol e i)))).sub
      (continuous_const.mul entropy_continuous)
  have positive (p : E → ℝ) (pm : p ∈ far) : 0 < deficit p := by
    have lower : ∀ e, 0 ≤ p e := pm.1.1
    have upper : ∀ e, p e ≤ 1 - eps := pm.1.2
    have total : ∑ e, p e = 1 := pm.2
    apply sub_pos.mpr
    exact affine_entropy_strict symbol value t t_inj left right rows row_inj p lower total
      (two_atoms_of_bounded p lower total eps_pos upper)
  obtain ⟨δ, dp, dhalf, dfar⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ p ∈ far, δ * entropy p ≤ deficit p := by
    by_cases nonempty : far.Nonempty
    · obtain ⟨q, qm, qmin⟩ := outer.exists_isMinOn nonempty continuous_deficit.continuousOn
      have qpos := positive q qm
      have den : 0 < N + 1 := by linarith only [Npos]
      let d := min (1/2 : ℝ) (deficit q / (N+1))
      have de : 0 < d := lt_min (by norm_num) (div_pos qpos den)
      refine ⟨d, de, min_le_left _ _, ?_⟩
      intro p pm
      calc
        _ ≤ d * N := mul_le_mul_of_nonneg_left (entropy_le_card p pm.1.1) de.le
        _ ≤ (deficit q / (N+1)) * N := mul_le_mul_of_nonneg_right (min_le_right _ _) Npos
        _ ≤ (deficit q / (N+1)) * (N+1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg qpos.le den.le)
        _ = deficit q := div_mul_cancel₀ _ den.ne'
        _ ≤ deficit p := qmin pm
    · exact ⟨1/2, by norm_num, le_rfl, fun p pm => (nonempty ⟨p,pm⟩).elim⟩
  refine ⟨2+δ, by linarith, by linarith, ?_⟩
  intro p hp total
  by_cases near : ∃ e, 1 - p e < eps
  · obtain ⟨e, he⟩ := near
    rcases (sub_nonneg.mpr (law_at_most_one p hp total e)).eq_or_lt with zero | pos
    · rw [entropy_point_mass p hp total (by linarith only [zero]), mul_zero]
      exact Finset.sum_nonneg fun i _ =>
        entropy_nonnegative _ (push_nonneg _ _ hp) ((push_total _ _).trans total)
    have logbound := Real.log_le_log pos he.le
    change log (1 - p e) ≤ log (exp (-5*(N+1))) at logbound
    rw [log_exp] at logbound
    have small : 5*N ≤ -log (1-p e) := by linarith only [logbound]
    have pair_inj (i j : Fin 4) (ij : i ≠ j) :
        Function.Injective (fun e => (symbol e i, symbol e j)) := by
      intro x y eq
      exact row_inj (affine_row_pair_injective t_inj (rows x) (rows y) ij
        (congrArg value (congrArg Prod.fst eq)) (congrArg value (congrArg Prod.snd eq)))
    exact (mul_le_mul_of_nonneg_right (by linarith : 2+δ ≤ 5/2)
      (entropy_nonnegative p hp total)).trans
      (entropy_gap_near_atom symbol pair_inj p hp total e pos small)
  · have upper (e : E) : p e ≤ 1 - eps := by
      have not_near : ¬ 1 - p e < eps := fun h => near ⟨e,h⟩
      linarith only [le_of_not_gt not_near]
    have pm : p ∈ far := ⟨⟨hp,upper⟩,total⟩
    have bound := dfar p pm
    dsimp only [deficit] at bound
    rw [add_mul]
    linarith only [bound]

end Erdos101FiniteAlphabet

#print axioms Erdos101FiniteAlphabet.entropy_continuous
#print axioms Erdos101FiniteAlphabet.affine_entropy_uniform_gap
