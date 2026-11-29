import RelativeEntropy

/-! Relate relative entropy of a pair law to the existing coordinate entropies. -/

namespace Erdos101FiniteAlphabet

open Finset Real Erdos101Entropy Erdos101SignEntropy
open private push_mono_fiber from JointEntropy

noncomputable def jointPair {E A : Type*} [Fintype E] [DecidableEq A]
    (f g : E → A) (p : E → ℝ) : A × A → ℝ :=
  push (fun e => (f e, g e)) p

noncomputable def independentPair {E A : Type*} [Fintype E] [DecidableEq A]
    (f g : E → A) (p : E → ℝ) (x : A × A) : ℝ :=
  push f p x.1 * push g p x.2

theorem jointPair_nonneg {E A : Type*} [Fintype E] [DecidableEq A]
    (f g : E → A) (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) :
    ∀ x, 0 ≤ jointPair f g p x :=
  push_nonneg _ _ hp

theorem independentPair_nonneg {E A : Type*} [Fintype E] [DecidableEq A]
    (f g : E → A) (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) :
    ∀ x, 0 ≤ independentPair f g p x :=
  fun x => mul_nonneg (push_nonneg f p hp x.1) (push_nonneg g p hp x.2)

theorem pair_support {E A : Type*} [Fintype E] [DecidableEq A]
    (f g : E → A) (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) :
    ∀ x, 0 < jointPair f g p x → 0 < independentPair f g p x := by
  intro x pos
  apply mul_pos
  · exact pos.trans_le (push_mono_fiber (fun e => (f e, g e)) f p hp
      (fun _ h => congrArg Prod.fst h))
  · exact pos.trans_le (push_mono_fiber (fun e => (f e, g e)) g p hp
      (fun _ h => congrArg Prod.snd h))

theorem jointPair_total {E A : Type*} [Fintype E] [Fintype A] [DecidableEq A]
    (f g : E → A) (p : E → ℝ) (total : ∑ e, p e = 1) :
    ∑ x, jointPair f g p x = 1 :=
  (push_total _ _).trans total

theorem independentPair_total {E A : Type*} [Fintype E] [Fintype A] [DecidableEq A]
    (f g : E → A) (p : E → ℝ) (total : ∑ e, p e = 1) :
    ∑ x, independentPair f g p x = 1 := by
  unfold independentPair
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, (push_total g p).trans total, mul_one]
  exact (push_total f p).trans total

theorem pair_relative_eq_gap {E A : Type*} [Fintype E] [Fintype A] [DecidableEq A]
    (f g : E → A) (injective : Function.Injective (fun e => (f e, g e)))
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) (total : ∑ e, p e = 1) :
    relativeEntropy (jointPair f g p) (independentPair f g p) =
      entropy (push f p) + entropy (push g p) - entropy p := by
  let s (e : E) := (f e, g e)
  let j := jointPair f g p
  let q := independentPair f g p
  let l := push f p
  let r := push g p
  have score : (∑ x, j x * (log (q x) - log (j x))) = entropy p - (entropy l + entropy r) := by
    calc
      _ = ∑ e, p e * (log (q (s e)) - log (j (s e))) :=
        push_weight s p (fun x => log (q x) - log (j x))
      _ = (∑ e, p e * log (l (f e))) + (∑ e, p e * log (r (g e))) - (∑ e, p e * log (p e)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro e _
        by_cases zero : p e = 0
        · simp [zero]
        have ep : 0 < p e := lt_of_le_of_ne (hp e) (fun eq => zero eq.symm)
        have lp := ep.trans_le (push_at_least f p hp e)
        have rp := ep.trans_le (push_at_least g p hp e)
        rw [show j (s e) = p e from push_at_of_injective s injective p e]
        change p e * (log (l (f e) * r (g e)) - log (p e)) =
          p e * log (l (f e)) + p e * log (r (g e)) - p e * log (p e)
        rw [log_mul lp.ne' rp.ne']
        ring
      _ = _ := by
        rw [← push_weight f p (fun x => log (l x)), ← push_weight g p (fun x => log (r x))]
        unfold entropy
        ring
  change relativeEntropy j q = entropy l + entropy r - entropy p
  unfold relativeEntropy cellGap
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    show (∑ x, q x) = 1 from independentPair_total f g p total,
    show (∑ x, j x) = 1 from jointPair_total f g p total, score]
  ring

#print axioms Erdos101FiniteAlphabet.pair_support
#print axioms Erdos101FiniteAlphabet.pair_relative_eq_gap

end Erdos101FiniteAlphabet
