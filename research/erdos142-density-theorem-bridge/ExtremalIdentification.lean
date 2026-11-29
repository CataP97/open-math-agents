import OAI.Combinatorics.Progressions.Results.Basic
import FormalConjecturesForMathlib.Combinatorics.AP.Basic

/-! The two formalizations count the same finite progression-free sets. -/

namespace Erdos142QuantitativeAdapter

open OAI.Erdos3
open scoped ENat

theorem free_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree (k : ℕ∞) ↔ APFree A k := by
  constructor
  · intro free h
    obtain ⟨a, d, hd, terms⟩ := h
    let f (i : Fin k) := a + i.val * d
    have hf : Function.Injective f := by
      intro i j hij
      apply Fin.ext
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    let T : Set ℕ := Set.range f
    have sub : T ⊆ A := by
      rintro _ ⟨i, rfl⟩
      exact terms i.val i.isLt
    have progression : T.IsAPOfLength (k : ℕ∞) := by
      refine ⟨a, d, ?_, ?_⟩
      · simpa using ENat.card_congr (Equiv.ofInjective f hf).symm
      · ext x
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨i.val, by exact_mod_cast i.isLt, by simp [f]⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨⟨i, by exact_mod_cast hi⟩, by simp [f]⟩
    have long : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
    exact (not_le_of_gt long) (free T sub progression)
  · intro free T sub h
    obtain ⟨a, d, hc, shape⟩ := h
    have dpos : 0 < d := by
      by_contra! nonpos
      have d0 : d = 0 := by omega
      have t_eq : T = {a} := by
        have hzero : (0 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
        ext x
        rw [shape, d0]
        simp only [Set.mem_ofPred_eq, nsmul_zero, add_zero, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨0, hzero, h.symm⟩⟩
      rw [t_eq] at hc
      have hk1 : (k : ℕ∞) = 1 := by simpa using hc.symm
      have : k = 1 := by exact_mod_cast hk1
      omega
    exact (free ⟨a, d, dpos, fun i hi => sub (by
      rw [shape]
      exact ⟨i, by exact_mod_cast hi, by rfl⟩)⟩).elim

theorem max_card_eq {k : ℕ} (hk : 1 < k) (N : ℕ) :
    Set.IsAPOfLengthFree.maxCard k N = extremalNumber k N := by
  unfold Set.IsAPOfLengthFree.maxCard
  apply IsGreatest.csSup_eq
  obtain ⟨S, sub, free, card⟩ := exists_extremalSet (show 0 < k by omega) N
  refine ⟨⟨S, sub, (free_iff hk).mpr free, card⟩, ?_⟩
  rintro a ⟨T, hT, freeT, rfl⟩
  exact card_le_extremalNumber hT ((free_iff hk).mp freeT)

#print axioms Erdos142QuantitativeAdapter.free_iff
#print axioms Erdos142QuantitativeAdapter.max_card_eq

end Erdos142QuantitativeAdapter
