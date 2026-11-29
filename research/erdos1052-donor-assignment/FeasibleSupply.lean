import Allocation
import JointOrder

/-! A finite allocation test for simultaneous prime-power demands with exponent caps. -/

namespace Erdos1052DonorAssignment

open Finset Erdos1052JointSupply

def recipients {ι κ : Type*} (R : Finset ι) (a : ι → κ → ℕ) (j : κ) : Finset ι :=
  R.filter (fun i => 0 < a i j)

noncomputable def requiredExponent {ι κ : Type*} (R : Finset ι)
    (p : ι → ℕ) (q : κ → ℕ) (a : ι → κ → ℕ) (j : κ) : ℕ :=
  (recipients R a j).lcm (fun i => halfOrder (q j) (p i) (a i j))

/-- An empty column has least admissible positive exponent one. -/
theorem column_criterion {ι κ : Type*} {R : Finset ι} {p : ι → ℕ}
    {q : κ → ℕ} {a : ι → κ → ℕ} {j : κ} {e : ℕ}
    (prime : ∀ i ∈ R, (p i).Prime) (odd : ∀ i ∈ R, p i ≠ 2) :
    let U := recipients R a j
    let d i := halfOrder (q j) (p i) (a i j)
    let L := requiredExponent R p q a j
    (∀ i ∈ R, (p i)^(a i j) ∣ 1 + (q j)^e) ↔
      (∀ i ∈ U, 0 < d i ∧ orderOf (q j : ZMod ((p i)^(a i j))) = 2*d i) ∧
      (∀ i ∈ U, ∀ k ∈ U, (d i).factorization 2 = (d k).factorization 2) ∧
      (U.Nonempty → OddMultiple L e) := by
  classical
  intro U d L
  have member {i : ι} (hi : i ∈ U) : i ∈ R ∧ 0 < a i j := Finset.mem_filter.mp hi
  by_cases nonempty : U.Nonempty
  · simp only [nonempty, true_implies]
    have criterion := joint_supply (q := q j) (e := e) (p := p) (k := fun i => a i j)
      nonempty (fun i hi => prime i (member hi).1)
      (fun i hi => odd i (member hi).1) (fun i hi => (member hi).2)
    refine Iff.trans ⟨fun h i hi => h i (member hi).1, ?_⟩ criterion
    intro h i hi
    by_cases positive : 0 < a i j
    · exact h i (Finset.mem_filter.mpr ⟨hi, positive⟩)
    · have z : a i j = 0 := by omega
      simp [z]
  · constructor
    · intro _
      exact ⟨fun i hi => (nonempty ⟨i, hi⟩).elim,
        fun i hi => (nonempty ⟨i, hi⟩).elim, fun h => (nonempty h).elim⟩
    intro _ i hi
    have zero : a i j = 0 := by
      by_contra! pos
      exact nonempty ⟨i, Finset.mem_filter.mpr ⟨hi, Nat.pos_of_ne_zero pos⟩⟩
    simp [zero]

/-- The allocation test under individual upper bounds on supplier exponents. -/
theorem capped_supply_iff {ι κ : Type*} {R : Finset ι} {S : Finset κ}
    {p k : ι → ℕ} {q B : κ → ℕ}
    (prime : ∀ i ∈ R, (p i).Prime) (odd : ∀ i ∈ R, p i ≠ 2) :
    (∃ e : κ → ℕ, (∀ j ∈ S, 0 < e j ∧ e j ≤ B j) ∧
      ∀ i ∈ R, (p i)^(k i) ∣ ∏ j ∈ S, (1 + (q j)^(e j))) ↔
      ∃ a : ι → κ → ℕ, (∀ i ∈ R, (∑ j ∈ S, a i j) = k i) ∧
        ∀ j ∈ S,
          let U := recipients R a j
          let d i := halfOrder (q j) (p i) (a i j)
          (∀ i ∈ U, 0 < d i ∧ orderOf (q j : ZMod ((p i)^(a i j))) = 2*d i) ∧
          (∀ i ∈ U, ∀ i' ∈ U, (d i).factorization 2 = (d i').factorization 2) ∧
          requiredExponent R p q a j ≤ B j := by
  classical
  constructor
  · rintro ⟨e, bounds, supply⟩
    have alloc (i : ι) : ∃ a : κ → ℕ, i ∈ R →
        (∑ j ∈ S, a j) = k i ∧ ∀ j ∈ S, (p i)^(a j) ∣ 1 + (q j)^(e j) := by
      by_cases hi : i ∈ R
      · obtain ⟨a, total, split⟩ := (prime_power_allocation (prime i hi)
          (fun _ _ => by omega)).mp (supply i hi)
        exact ⟨a, fun _ => ⟨total, split⟩⟩
      · exact ⟨fun _ => 0, fun h => (hi h).elim⟩
    choose a prop using alloc
    refine ⟨a, fun i hi => (prop i hi).1, ?_⟩
    intro j hj
    have col := (column_criterion (j := j) (e := e j) prime odd).mp
      (fun i hi => (prop i hi).2 j hj)
    refine ⟨col.1, col.2.1, ?_⟩
    let U := recipients R a j
    by_cases nonempty : U.Nonempty
    · obtain ⟨u, odd, eq⟩ := col.2.2 nonempty
      have dvd : requiredExponent R p q a j ∣ e j := ⟨u, eq⟩
      exact (Nat.le_of_dvd (bounds j hj).1 dvd).trans (bounds j hj).2
    · have empty := Finset.not_nonempty_iff_eq_empty.mp nonempty
      have one : requiredExponent R p q a j = 1 := by
        unfold requiredExponent
        rw [show recipients R a j = ∅ from empty, Finset.lcm_empty]
      rw [one]
      exact Nat.le_trans (bounds j hj).1 (bounds j hj).2
  · rintro ⟨a, totals, columns⟩
    let e := requiredExponent R p q a
    have positivity (j : κ) (hj : j ∈ S) : 0 < e j :=
      Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i hi => ((columns j hj).1 i hi).1.ne')
    refine ⟨e, fun j hj => ⟨positivity j hj, (columns j hj).2.2⟩, ?_⟩
    intro i hi
    apply (prime_power_allocation (prime i hi) (fun _ _ => by omega)).mpr
    refine ⟨fun j => a i j, totals i hi, ?_⟩
    intro j hj
    have col := columns j hj
    have cases := (column_criterion (j := j) (e := e j) prime odd).mpr
      ⟨col.1, col.2.1, fun _ => ⟨1, by decide, (Nat.mul_one _).symm⟩⟩
    exact cases i hi

end Erdos1052DonorAssignment

#print axioms Erdos1052DonorAssignment.column_criterion
#print axioms Erdos1052DonorAssignment.capped_supply_iff
