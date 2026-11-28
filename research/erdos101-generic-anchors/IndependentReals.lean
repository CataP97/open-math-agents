import Mathlib

/-! Existence of a finite algebraically independent family of real parameters. -/

namespace Erdos101ElevenAbscissae

open Cardinal
open scoped Cardinal

theorem exists_independent_reals (ι : Type) [Fintype ι] :
    ∃ v : ι → ℝ, AlgebraicIndependent ℚ v := by
  classical
  obtain ⟨S,hS⟩ := exists_isTranscendenceBasis ℚ ℝ
  have hRat : #ℚ = ℵ₀ := Cardinal.mk_eq_aleph0 ℚ
  have hNotAlg : ¬ Algebra.IsAlgebraic ℚ ℝ := by
    intro h
    let := h
    have hc : 𝔠 ≤ ℵ₀ := by
      simpa [Cardinal.mk_real,hRat] using Algebra.IsAlgebraic.cardinalMk_le_max ℚ ℝ
    exact Cardinal.aleph0_lt_continuum.not_ge hc
  let : Nonempty S := hS.nonempty_iff_transcendental.mpr
    (Algebra.transcendental_iff_not_isAlgebraic.mpr hNotAlg)
  have hLarge : ℵ₀ ≤ #S := by
    by_contra! hSmall
    have hEq : 𝔠 = ℵ₀ ⊔ #S ⊔ ℵ₀ := by
      simpa only [Cardinal.lift_id,Cardinal.mk_real,hRat] using hS.lift_cardinalMk_eq_max_lift
    rw [sup_eq_left.mpr hSmall.le,sup_idem] at hEq
    exact (ne_of_gt Cardinal.aleph0_lt_continuum) hEq
  let : Infinite S := Cardinal.aleph0_le_mk_iff.mp hLarge
  let e : ι → S := fun i => Infinite.natEmbedding S (Fintype.equivFin ι i).val
  have he : Function.Injective e :=
    (Infinite.natEmbedding S).injective.comp (Fin.val_injective.comp (Fintype.equivFin ι).injective)
  exact ⟨fun i => (e i).val,hS.1.comp e he⟩

#print axioms exists_independent_reals

end Erdos101ElevenAbscissae
