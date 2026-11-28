import FormalConjectures.ErdosProblems.«643»

/-! Exact forcing thresholds while at most two rank-sized edges fit. -/

namespace Erdos643SmallRanks

open Finset

private theorem threshold_of_maximal_family {n t : ℕ} {M : Finset (Finset (Fin n))}
    (hM : M.IsUniform t) (hFree : ¬ M.HasRepeatedDisjointUnion)
    (hMax : ∀ H : Finset (Finset (Fin n)), H.IsUniform t →
      ¬ H.HasRepeatedDisjointUnion → H.card ≤ M.card) :
    Erdos643.forcingThreshold n t = M.card + 1 := by
  obtain ⟨H, hH, hAvoid, hCard⟩ := Erdos643.exists_avoiding_maximizer n t
  have hUpper := hMax H hH hAvoid
  have hLower : M.card < Erdos643.forcingThreshold n t := by
    by_contra! h
    exact hFree ((Erdos643.forcingThreshold_le_iff n t M.card).mp h M hM le_rfl)
  omega

/-- Below twice the rank, every rank-sized edge can be kept. -/
theorem forcingThreshold_below_twice_rank {n t : ℕ} (h : n < 2 * t) :
    Erdos643.forcingThreshold n t = n.choose t + 1 := by
  classical
  let U := (univ : Finset (Fin n)).powersetCard t
  have hUniform : U.IsUniform t := fun E hE => (mem_powersetCard.mp hE).2
  have hFree : ¬ U.HasRepeatedDisjointUnion := by
    rintro ⟨A, hA, B, hB, _, _, _, _, hDis, _, _, _⟩
    have hSize := card_le_univ (A ∪ B)
    rw [card_union_of_disjoint hDis, hUniform A hA, hUniform B hB, Fintype.card_fin] at hSize
    omega
  have hAll (H : Finset (Finset (Fin n))) (hH : H.IsUniform t) : H ⊆ U :=
    fun E hE => mem_powersetCard.mpr ⟨subset_univ _, hH E hE⟩
  have hCount : U.card = n.choose t := by simp [U]
  rw [threshold_of_maximal_family hUniform hFree (fun H hH _ => card_le_card (hAll H hH)), hCount]

/-- At twice the rank, keep one edge from each complementary pair
and one additional edge. -/
theorem forcingThreshold_at_twice_rank (t : ℕ) (ht : 0 < t) :
    Erdos643.forcingThreshold (2 * t) t = (2 * t).choose t / 2 + 2 := by
  classical
  let U := (univ : Finset (Fin (2 * t))).powersetCard t
  obtain ⟨E₀, _, hE₀⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (2 * t))))
    (n := t) (by simp; omega)
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < E₀.card by omega)
  let left (H : Finset (Finset (Fin (2 * t)))) := H.filter (fun E => v ∈ E)
  let right (H : Finset (Finset (Fin (2 * t)))) :=
    (H.filter (fun E => v ∉ E)).image (fun E => Eᶜ)
  have hComplInj : Function.Injective (fun E : Finset (Fin (2 * t)) => Eᶜ) := by
    intro A B h
    simpa only [compl_compl] using congrArg (fun E : Finset (Fin (2 * t)) => Eᶜ) h
  have hLeft {H E} : E ∈ left H ↔ E ∈ H ∧ v ∈ E := mem_filter
  have hRight {H E} : E ∈ right H ↔ Eᶜ ∈ H ∧ v ∈ E := by
    constructor
    · intro h
      obtain ⟨D, hD, rfl⟩ := mem_image.mp h
      obtain ⟨hMem, hOutside⟩ := mem_filter.mp hD
      exact ⟨by simpa only [compl_compl] using hMem, mem_compl.mpr hOutside⟩
    · rintro ⟨hMem, hInside⟩
      exact mem_image.mpr ⟨Eᶜ, mem_filter.mpr
        ⟨hMem, fun h => (mem_compl.mp h) hInside⟩, compl_compl E⟩
  have hParts (H) : (left H).card + (right H).card = H.card := by
    unfold left right
    rw [card_image_of_injective _ hComplInj]
    exact card_filter_add_card_filter_not (fun E => v ∈ E)
  have hAll (E) : E ∈ U ↔ E.card = t := by
    simp [U, mem_powersetCard]
  have hComplement {E : Finset (Fin (2 * t))} (h : E.card = t) : Eᶜ.card = t := by
    rw [card_compl, Fintype.card_fin, h]
    omega
  have hHalves : right U = left U := by
    ext E
    rw [hRight, hLeft, hAll, hAll]
    constructor
    · rintro ⟨hE, hV⟩
      exact ⟨by simpa only [compl_compl] using hComplement hE, hV⟩
    · rintro ⟨hE, hV⟩
      exact ⟨hComplement hE, hV⟩
  have hCardU : U.card = (2 * t).choose t := by simp [U]
  have hHalf : (left U).card = (2 * t).choose t / 2 := by
    have h := hParts U
    rw [hHalves, hCardU] at h
    omega
  have hCross {A B : Finset (Fin (2 * t))} (ha : v ∈ A) (hb : v ∈ B) : A ≠ Bᶜ :=
    fun h => (mem_compl.mp (h ▸ ha)) hb
  let M := insert E₀ᶜ (left U)
  have hM : M.IsUniform t := by
    intro E hE
    rcases mem_insert.mp hE with rfl | hE
    · exact hComplement hE₀
    · exact (hAll E).mp (hLeft.mp hE).1
  have hUnique {E} (hE : E ∈ M) (hOut : v ∉ E) : E = E₀ᶜ := by
    exact (mem_insert.mp hE).resolve_right (fun h => hOut (hLeft.mp h).2)
  have hFree : ¬ M.HasRepeatedDisjointUnion := by
    rintro ⟨A, hA, B, hB, C, hC, D, hD, hAB, hCD, _, _, _, hAC, hAD, hBC, hBD⟩
    have hEither {E F : Finset (Fin (2 * t))} (h : Disjoint E F) : v ∉ E ∨ v ∉ F := by
      by_cases hv : v ∈ E
      · exact Or.inr (fun hf => disjoint_left.mp h hv hf)
      · exact Or.inl hv
    rcases hEither hAB with ha | hb <;> rcases hEither hCD with hc | hd
    · exact hAC ((hUnique hA ha).trans (hUnique hC hc).symm)
    · exact hAD ((hUnique hA ha).trans (hUnique hD hd).symm)
    · exact hBC ((hUnique hB hb).trans (hUnique hC hc).symm)
    · exact hBD ((hUnique hB hb).trans (hUnique hD hd).symm)
  have hCardM : M.card = (left U).card + 1 := by
    apply card_insert_of_notMem
    exact fun h => (mem_compl.mp (hLeft.mp h).2) hv
  have hOptimal (H : Finset (Finset (Fin (2 * t)))) (hH : H.IsUniform t)
      (hAvoid : ¬ H.HasRepeatedDisjointUnion) : H.card ≤ M.card := by
    have hUnion : left H ∪ right H ⊆ left U := by
      intro E hE
      rcases mem_union.mp hE with hE | hE
      · obtain ⟨hMem, hV⟩ := hLeft.mp hE
        exact hLeft.mpr ⟨(hAll E).mpr (hH E hMem), hV⟩
      · obtain ⟨hMem, hV⟩ := hRight.mp hE
        have hECard : E.card = t := by simpa only [compl_compl] using hComplement (hH Eᶜ hMem)
        exact hLeft.mpr ⟨(hAll E).mpr hECard, hV⟩
    have hIntersect : (left H ∩ right H).card ≤ 1 := by
      by_contra! hTooMany
      obtain ⟨A, C, hA, hC, hNe⟩ := one_lt_card_iff.mp hTooMany
      obtain ⟨hAmem, hAv⟩ := hLeft.mp (mem_inter.mp hA).1
      obtain ⟨hCmem, hCv⟩ := hLeft.mp (mem_inter.mp hC).1
      have hAcomp := (hRight.mp (mem_inter.mp hA).2).1
      have hCcomp := (hRight.mp (mem_inter.mp hC).2).1
      exact hAvoid ⟨A, hAmem, Aᶜ, hAcomp, C, hCmem, Cᶜ, hCcomp,
        disjoint_compl_right, disjoint_compl_right, by simp,
        hCross hAv hAv, hCross hCv hCv, hNe, hCross hAv hCv,
        (hCross hCv hAv).symm, fun he => hNe (hComplInj he)⟩
    have hUnionCount := card_le_card hUnion
    have hSplit := card_union_add_card_inter (left H) (right H)
    rw [hParts H] at hSplit
    rw [hCardM]
    omega
  rw [threshold_of_maximal_family hM hFree hOptimal, hCardM, hHalf]

#print axioms forcingThreshold_below_twice_rank
#print axioms forcingThreshold_at_twice_rank

end Erdos643SmallRanks
