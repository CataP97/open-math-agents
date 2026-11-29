import SignGain
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A pair of coordinates can detect a fixed fraction of the mass leaving an atom. -/

namespace Erdos101SignEntropy

open Finset Real Erdos101Entropy Erdos101FiniteAlphabet

noncomputable def escapeMass {E A : Type*} [Fintype E] [DecidableEq A]
    (p : E → ℝ) (f g : E → A) (x : E) : ℝ :=
  ∑ z, if f z ≠ f x ∧ g z ≠ g x then p z else 0

theorem escape_entropy_test {E A : Type*} [Fintype E] [Fintype A] [DecidableEq A]
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) (total : ∑ e, p e = 1)
    (f g : E → A) (injective : Function.Injective (fun e => (f e,g e))) (x : E) :
    log 2 * escapeMass p f g x - (1-p x)^2 ≤
      entropy (push f p) + entropy (push g p) - entropy p := by
  let j := jointPair f g p
  let q := independentPair f g p
  let event := ((univ : Finset A).erase (f x)) ×ˢ ((univ : Finset A).erase (g x))
  have filter_event : (univ : Finset (A×A)).filter (fun a => a ∈ event) = event := by
    ext a
    simp
  have jmass : (∑ a ∈ event, j a) = escapeMass p f g x := by
    calc
      _ = ∑ a ∈ univ.filter (fun a => a∈event), j a := by rw [filter_event]
      _ = ∑ a, j a * (if a∈event then 1 else 0) := by
        simp only [Finset.sum_filter, mul_ite, mul_one, mul_zero]
      _ = ∑ e, p e * (if (f e,g e)∈event then 1 else 0) :=
        push_weight (fun e => (f e,g e)) p (fun a => if a∈event then 1 else 0)
      _ = _ := by
        simp [event, escapeMass, Finset.mem_product, mul_ite]
  have qmass : (∑ a ∈ event, q a) =
      (1-push f p (f x))*(1-push g p (g x)) := by
    unfold event q independentPair
    rw [Finset.sum_product]
    simp only [← Finset.mul_sum]
    rw [← Finset.sum_mul, erase_total _ ((push_total _ _).trans total),
      erase_total _ ((push_total _ _).trans total)]
  have qbound : (∑ a ∈ event, q a) ≤ (1-p x)^2 := by
    rw [qmass, pow_two]
    have head := law_at_most_one p hp total x
    exact mul_le_mul
      (sub_le_sub_left (push_at_least f p hp x) _)
      (sub_le_sub_left (push_at_least g p hp x) _)
      (sub_nonneg.mpr (law_at_most_one _ (push_nonneg _ _ hp) ((push_total _ _).trans total) _))
      (sub_nonneg.mpr head)
  have test := event_test j q (jointPair_nonneg f g p hp) (independentPair_nonneg f g p hp)
    (pair_support f g p hp) event
  rw [jmass, show relativeEntropy j q = _ from pair_relative_eq_gap f g injective p hp total] at test
  linarith only [qbound, test]

private theorem one_escape_pair {E A : Type*} [DecidableEq A]
    (symbol : E → Fin 4 → A)
    (inj : ∀ i j, i ≠ j → Function.Injective (fun e : E => (symbol e i,symbol e j)))
    {x z : E} (different : z ≠ x) :
    (symbol z 0 ≠ symbol x 0 ∧ symbol z 1 ≠ symbol x 1) ∨
    (symbol z 1 ≠ symbol x 1 ∧ symbol z 2 ≠ symbol x 2) ∨
    (symbol z 0 ≠ symbol x 0 ∧ symbol z 2 ≠ symbol x 2) := by
  by_cases a : symbol z 0 = symbol x 0
  · have b : symbol z 1 ≠ symbol x 1 := fun h =>
      different (inj 0 1 (by decide) (Prod.ext a h))
    have c : symbol z 2 ≠ symbol x 2 := fun h =>
      different (inj 0 2 (by decide) (Prod.ext a h))
    exact Or.inr (Or.inl ⟨b,c⟩)
  · by_cases b : symbol z 1 = symbol x 1
    · have c : symbol z 2 ≠ symbol x 2 := fun h =>
        different (inj 1 2 (by decide) (Prod.ext b h))
      exact Or.inr (Or.inr ⟨a,c⟩)
    · exact Or.inl ⟨a,b⟩

theorem escape_mass_coverage {E A : Type*} [Fintype E] [DecidableEq A] [DecidableEq E]
    (symbol : E → Fin 4 → A)
    (inj : ∀ i j, i ≠ j → Function.Injective (fun e : E => (symbol e i,symbol e j)))
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) (total : ∑ e, p e = 1) (x : E) :
    let f i (e : E) := symbol e i
    1-p x ≤ escapeMass p (f 0) (f 1) x + escapeMass p (f 1) (f 2) x +
      escapeMass p (f 0) (f 2) x := by
  intro f
  let W (i j : Fin 4) (z : E) : ℝ :=
    if f i z ≠ f i x ∧ f j z ≠ f j x then p z else 0
  have nonneg (i j : Fin 4) (z : E) : 0 ≤ W i j z := by
    unfold W
    split <;> simp [hp]
  have each (z : E) : (if z=x then 0 else p z) ≤ W 0 1 z+W 1 2 z+W 0 2 z := by
    by_cases dz : z=x
    · simp only [if_pos dz]
      exact add_nonneg (add_nonneg (nonneg _ _ _) (nonneg _ _ _)) (nonneg _ _ _)
    rw [if_neg dz]
    obtain h | h | h := one_escape_pair symbol inj dz
    · have h01 : W 0 1 z = p z := if_pos h
      linarith only [h01, nonneg 1 2 z, nonneg 0 2 z]
    · have h12 : W 1 2 z = p z := if_pos h
      linarith only [h12, nonneg 0 1 z, nonneg 0 2 z]
    · have h02 : W 0 2 z = p z := if_pos h
      linarith only [h02, nonneg 0 1 z, nonneg 1 2 z]
  have tail : (∑ z, if z=x then 0 else p z) = 1-p x := by
    rw [← erase_total p total x]
    have eq : (univ : Finset E).erase x = univ.filter (fun z => z ≠ x) := by ext z; simp
    rw [eq, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases eq : z=x <;> simp [eq]
  have bound := Finset.sum_le_sum (s:=univ) (fun z _ => each z)
  rw [tail, Finset.sum_add_distrib, Finset.sum_add_distrib] at bound
  exact bound

theorem near_entropy_gain {E A : Type*} [Fintype E] [Fintype A]
    [DecidableEq E] [DecidableEq A]
    (symbol : E → Fin 4 → A)
    (inj : ∀ i j, i ≠ j → Function.Injective (fun e : E => (symbol e i,symbol e j)))
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) (total : ∑ e, p e = 1) (x : E) :
    (1-p x)/6-(1-p x)^2 ≤ (∑ n, entropy (push (fun e => symbol e n) p))-2*entropy p := by
  let u := 1-p x
  let f i (z : E) := symbol z i
  let W (i j : Fin 4) := escapeMass p (f i) (f j) x
  have u0 : 0 ≤ u := sub_nonneg.mpr (law_at_most_one p hp total x)
  have covered : u ≤ W 0 1+W 1 2+W 0 2 := escape_mass_coverage symbol inj p hp total x
  have some_pair : u/3 ≤ W 0 1 ∨ u/3 ≤ W 1 2 ∨ u/3 ≤ W 0 2 := by
    by_contra! h
    linarith only [covered, h.1, h.2.1, h.2.2]
  have bound (i j : Fin 4) (ne : i ≠ j) (mass : u/3 ≤ W i j) :
      u/6-u^2 ≤ (∑ n, entropy (push (f n) p))-2*entropy p := by
    have loghalf : (1/2:ℝ) ≤ log 2 := by linarith only [Real.log_two_gt_d9]
    have wm : 0 ≤ W i j := (div_nonneg u0 (by norm_num : (0:ℝ)≤3)).trans mass
    have lower := mul_le_mul_of_nonneg_right loghalf wm
    have test := escape_entropy_test p hp total (f i) (f j) (inj i j ne) x
    change log 2 * W i j - u^2 ≤ _ at test
    have full := test.trans (pair_gap_le_four symbol inj p hp total ne)
    linarith only [mass, lower, full]
  rcases some_pair with h | h | h
  · exact bound 0 1 (by decide) h
  · exact bound 1 2 (by decide) h
  · exact bound 0 2 (by decide) h

#print axioms Erdos101SignEntropy.escape_entropy_test
#print axioms Erdos101SignEntropy.escape_mass_coverage
#print axioms Erdos101SignEntropy.near_entropy_gain

end Erdos101SignEntropy
