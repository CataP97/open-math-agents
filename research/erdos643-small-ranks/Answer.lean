import RankTwo
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Assemble the explicit asymptotic of Erdős #643(i) from its rank cases. -/

namespace Erdos643SmallRanks

open Finset Filter Asymptotics SimpleGraph

/-- A one-uniform family has at most one edge per vertex, and no forbidden pair. -/
theorem forcingThreshold_one (n : ℕ) : Erdos643.forcingThreshold n 1 = n+1 := by
  classical
  let S := (univ : Finset (Fin n)).image fun v => ({v} : Finset (Fin n))
  have hCard : S.card = n := by
    rw [card_image_of_injective _ Finset.singleton_injective]
    simp
  have hAll (H : Finset (Finset (Fin n))) (hH : H.IsUniform 1) : H ⊆ S := by
    intro e he
    obtain ⟨v,rfl⟩ := card_eq_one.mp (hH e he)
    exact mem_image.mpr ⟨v,mem_univ _,rfl⟩
  have hUniform : S.IsUniform 1 := by
    intro e he
    obtain ⟨v,_,rfl⟩ := mem_image.mp he
    exact card_singleton v
  have hAvoid : ¬ S.HasRepeatedDisjointUnion := by
    rintro ⟨A,hA,B,hB,C,hC,D,_,_,_,hEqual,_,_,hAC,_,hBC,_⟩
    obtain ⟨a,_,rfl⟩ := mem_image.mp hA
    obtain ⟨b,_,rfl⟩ := mem_image.mp hB
    obtain ⟨c,_,rfl⟩ := mem_image.mp hC
    have hc : c ∈ ({a} : Finset (Fin n)) ∪ {b} := by
      rw [hEqual]
      exact mem_union_left _ (mem_singleton_self _)
    rcases mem_union.mp hc with hc | hc
    · have he := mem_singleton.mp hc
      exact hAC (by rw [he])
    · have he := mem_singleton.mp hc
      exact hBC (by rw [he])
  apply le_antisymm
  · apply (Erdos643.forcingThreshold_le_iff n 1 (n+1)).mpr
    intro H hH hBig
    have hUpper := card_le_card (hAll H hH)
    rw [hCard] at hUpper
    omega
  · by_contra! h
    have hSmall : Erdos643.forcingThreshold n 1 ≤ S.card := by rw [hCard]; omega
    exact hAvoid ((Erdos643.forcingThreshold_le_iff n 1 _).mp le_rfl S hUniform hSmall)

private theorem rank_one_asymptotic :
    (fun n : ℕ => (Erdos643.forcingThreshold n 1 : ℝ)) ~[atTop] (fun n : ℕ => (n : ℝ)) := by
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hNorm : Tendsto (norm ∘ fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_norm_atTop_atTop.comp hCast
  have hRefl : (fun n : ℕ => (n : ℝ)) ~[atTop] (fun n : ℕ => (n : ℝ)) := IsEquivalent.refl
  simpa only [forcingThreshold_one,Nat.cast_add,Nat.cast_one] using
    hRefl.add_const_of_norm_tendsto_atTop (c := (1 : ℝ)) hNorm

private theorem rank_two_asymptotic_of_cycle
    (hTwo : (fun n : ℕ => (SimpleGraph.extremalNumber n (cycleGraph 4) : ℝ)) ~[atTop]
      fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) / 2) :
    (fun n : ℕ => (Erdos643.forcingThreshold n 2 : ℝ)) ~[atTop]
      fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) / 2 := by
  have hPower := (tendsto_rpow_atTop (by norm_num : 0 < (3/2 : ℝ))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hGrow : Tendsto (fun n : ℕ => (n : ℝ)^(3/2 : ℝ)/2) atTop atTop := by
    simpa only [Function.comp_apply,div_eq_mul_inv] using
      hPower.atTop_mul_const (by norm_num : 0 < (2:ℝ)⁻¹)
  have hNorm := tendsto_norm_atTop_atTop.comp hGrow
  simpa only [forcingThreshold_two,Nat.cast_add,Nat.cast_one] using
    hTwo.add_const_of_norm_tendsto_atTop (c := (1 : ℝ)) hNorm

/-- The explicit expression for the rank-one, rank-two and higher-rank asymptotics. -/
noncomputable def forcingAsymptotic (t n : ℕ) : ℝ :=
  if t = 1 then (n : ℝ)
  else if t = 2 then (n : ℝ)^(3/2 : ℝ)/2
  else (n.choose (t-1) : ℝ)

/-- The graph asymptotic and part (ii) give the answer to part (i). -/
theorem parts_i_from_cycle_and_high_ranks
    (hTwo : (fun n : ℕ => (SimpleGraph.extremalNumber n (cycleGraph 4) : ℝ)) ~[atTop]
      fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) / 2)
    (hHigh : type_of% @Erdos643.erdos_643.parts.ii) :
    ∀ t : ℕ, 1 ≤ t →
      (fun n => (Erdos643.forcingThreshold n t : ℝ)) ~[atTop] forcingAsymptotic t := by
  intro t ht
  change (fun n => (Erdos643.forcingThreshold n t : ℝ)) ~[atTop] (fun n =>
    if t = 1 then (n : ℝ) else if t = 2 then (n : ℝ)^(3/2 : ℝ)/2 else (n.choose (t-1) : ℝ))
  by_cases h1 : t = 1
  · subst t
    exact rank_one_asymptotic
  by_cases h2 : t = 2
  · subst t
    exact rank_two_asymptotic_of_cycle hTwo
  simpa only [if_neg h1,if_neg h2] using hHigh t (by omega)

#print axioms forcingThreshold_one
#print axioms parts_i_from_cycle_and_high_ranks

end Erdos643SmallRanks
