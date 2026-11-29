import FeasibleSupply

/-! A partial allocation with one selected supplier per recipient. -/

namespace Erdos1052DonorAssignment

open Finset Erdos1052JointSupply

def ceilingDemand {κ : Type*} (S : Finset κ) (p k : ℕ) (g : κ → ℕ) : ℕ :=
  k ⌈/⌉ (S.filter (fun j => p ∣ g j)).card

theorem ceiling_assignment {ι κ : Type*} [Nonempty κ] [DecidableEq κ] {R : Finset ι} {S : Finset κ}
    {p k : ι → ℕ} {q e : κ → ℕ}
    (prime : ∀ i ∈ R, (p i).Prime) (odd : ∀ i ∈ R, p i ≠ 2)
    (demand : ∀ i ∈ R, 0 < k i)
    (supply : ∀ i ∈ R, (p i)^(k i) ∣ ∏ j ∈ S, (1 + (q j)^(e j))) :
    let h i := ceilingDemand S (p i) (k i) (fun j => 1 + (q j)^(e j))
    ∃ f : ι → κ, (∀ i ∈ R, f i ∈ S ∧ 0 < h i) ∧
      ∀ j ∈ S,
        let U := R.filter (fun i => f i = j)
        let d i := halfOrder (q j) (p i) (h i)
        (∀ i ∈ U, 0 < d i ∧ orderOf (q j : ZMod ((p i)^(h i))) = 2*d i) ∧
        (∀ i ∈ U, ∀ i' ∈ U, (d i).factorization 2 = (d i').factorization 2) ∧
        U.lcm d ∣ e j := by
  classical
  intro h
  have assignments (i : ι) : ∃ j : κ, i ∈ R →
      j ∈ S ∧ 0 < h i ∧ (p i)^(h i) ∣ 1 + (q j)^(e j) := by
    by_cases hi : i ∈ R
    · obtain ⟨j, hD, div⟩ := exists_ceiling_share (prime i hi) (fun _ _ => by omega)
        (demand i hi) (supply i hi)
      let D := S.filter (fun j => p i ∣ 1 + (q j)^(e j))
      have pos : 0 < h i := by
        by_contra! zero
        have card_pos : 0 < D.card := Finset.card_pos.mpr ⟨j, hD⟩
        have b := (ceilDiv_le_iff_le_smul (β := ℕ) card_pos).mp zero
        simp at b
        exact (demand i hi).ne' b
      exact ⟨j, fun _ => ⟨(Finset.mem_filter.mp hD).1, pos, div⟩⟩
    · exact ⟨Classical.arbitrary κ, fun h => (hi h).elim⟩
  choose f prop using assignments
  refine ⟨f, fun i hi => ⟨(prop i hi).1, (prop i hi).2.1⟩, ?_⟩
  intro j hj U d
  have restrict {i : ι} (hi : i ∈ U) : i ∈ R ∧ f i = j := Finset.mem_filter.mp hi
  by_cases nonempty : U.Nonempty
  · have order := (joint_supply (e := e j) (q := q j) (p := p) (k := h) nonempty
      (fun i hi => prime i (restrict hi).1) (fun i hi => odd i (restrict hi).1)
      (fun i hi => (prop i (restrict hi).1).2.1)).mp (fun i hi => by
        have item := (prop i (restrict hi).1).2.2
        simpa [(restrict hi).2] using item)
    obtain ⟨u, _, eq⟩ := order.2.2
    exact ⟨order.1, order.2.1, ⟨u, eq⟩⟩
  · refine ⟨fun i hi => (nonempty ⟨i, hi⟩).elim, fun i hi => (nonempty ⟨i, hi⟩).elim, ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp nonempty, Finset.lcm_empty]
    exact one_dvd _

end Erdos1052DonorAssignment

#print axioms Erdos1052DonorAssignment.ceiling_assignment
