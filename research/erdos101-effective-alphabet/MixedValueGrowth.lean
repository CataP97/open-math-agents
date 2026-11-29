import AffineRows

/-! Each round of completing three mixed pairs doubles the coordinate excess. -/

namespace Erdos101FiniteAlphabet

open Finset

private theorem sum_card_lower {A B C : Finset ℝ}
    (ha : A.Nonempty) (hb : B.Nonempty)
    (covers : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ C) :
    A.card + B.card ≤ C.card + 1 := by
  classical
  let a := A.max' ha
  let b := B.min' hb
  have haA : a ∈ A := max'_mem _ _
  have hbB : b ∈ B := min'_mem _ _
  let L := A.image (fun x => x + b)
  let R := B.image (fun y => a + y)
  have lc : L.card = A.card :=
    card_image_of_injective _ (fun x y h => add_right_cancel h)
  have rc : R.card = B.card :=
    card_image_of_injective _ (fun x y h => add_left_cancel h)
  have join : L ∪ R ⊆ C := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact covers x hx b hbB
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      exact covers a haA y hy
  have common : L ∩ R ⊆ {a + b} := by
    intro z hz
    obtain ⟨zl, zr⟩ := mem_inter.mp hz
    obtain ⟨x, hx, xz⟩ := mem_image.mp zl
    obtain ⟨y, hy, yz⟩ := mem_image.mp zr
    have xle : x ≤ a := le_max' _ _ hx
    have yle : b ≤ y := min'_le _ _ hy
    apply mem_singleton.mpr
    exact le_antisymm (by linarith only [xle, xz]) (by linarith only [yle, yz])
  have it := card_le_card common
  have ut := card_le_card join
  have total := card_union_add_card_inter L R
  rw [card_singleton] at it
  omega

private theorem linear_mix_card {A B C : Finset ℝ} {s t : ℝ}
    (ha : A.Nonempty) (hb : B.Nonempty) (hs : s ≠ 0) (ht : t ≠ 0)
    (covers : ∀ a ∈ A, ∀ b ∈ B, s*a + t*b ∈ C) :
    A.card + B.card ≤ C.card + 1 := by
  classical
  have bound := sum_card_lower (A := A.image (s * ·)) (B := B.image (t * ·))
    (C := C) (ha.image _) (hb.image _) (by
      intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      exact covers a ha b hb)
  have ca : (A.image (fun x : ℝ => s*x)).card = A.card :=
    card_image_of_injective _ (mul_right_injective₀ hs)
  have cb : (B.image (fun x : ℝ => t*x)).card = B.card :=
    card_image_of_injective _ (mul_right_injective₀ ht)
  simpa only [ca, cb] using bound

def Crosses (A B : Finset (Fin 4 → ℝ)) (i j : Fin 4) : Prop :=
  ∀ x ∈ values A i, ∀ y ∈ values A j, ∃ z ∈ B, z i = x ∧ z j = y

theorem cross_card_growth {A B : Finset (Fin 4 → ℝ)} {t : Fin 4 → ℝ}
    (hA : A.Nonempty) (hB : ∀ z ∈ B, AffineRow t z)
    (inj : Function.Injective t) {i j k : Fin 4}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (cross : Crosses A B i j) :
    (values A i).card + (values A j).card ≤ (values B k).card + 1 := by
  classical
  let s := (t j - t k) / (t j - t i)
  let u := (t k - t i) / (t j - t i)
  have den : t j - t i ≠ 0 := sub_ne_zero.mpr (fun h => ij (inj h).symm)
  have hs : s ≠ 0 := div_ne_zero (sub_ne_zero.mpr (fun h => jk (inj h))) den
  have hu : u ≠ 0 := div_ne_zero (sub_ne_zero.mpr (fun h => ik (inj h).symm)) den
  have live (i : Fin 4) : (values A i).Nonempty := by
    obtain ⟨z, hz⟩ := hA
    exact ⟨z i, mem_values hz i⟩
  apply linear_mix_card (live i) (live j) hs hu
  intro x hx y hy
  obtain ⟨z, zh, xi, yj⟩ := cross x hx y hy
  have equation : z k = s * z i + u * z j := by
    obtain ⟨a, d, zt⟩ := hB z zh
    rw [zt k, zt i, zt j]
    dsimp [s, u]
    field_simp [den]
    ring
  rw [← xi, ← yj, ← equation]
  exact mem_values zh k

noncomputable def coordinateExcess (A : Finset (Fin 4 → ℝ)) : ℕ :=
  ((values A 0).card - 1) + ((values A 1).card - 1) + ((values A 3).card - 1)

theorem coordinate_excess_doubles {A B : Finset (Fin 4 → ℝ)} {t : Fin 4 → ℝ}
    (hA : A.Nonempty) (hB : ∀ z ∈ B, AffineRow t z) (inj : Function.Injective t)
    (cross : Crosses A B 0 1 ∧ Crosses A B 0 3 ∧ Crosses A B 1 3) :
    2 * coordinateExcess A ≤ coordinateExcess B := by
  have h0 := cross_card_growth hA hB inj (k := 0) (by decide) (by decide) (by decide) cross.2.2
  have h1 := cross_card_growth hA hB inj (k := 1) (by decide) (by decide) (by decide) cross.2.1
  have h3 := cross_card_growth hA hB inj (k := 3) (by decide) (by decide) (by decide) cross.1
  obtain ⟨z, hz⟩ := hA
  have size (i : Fin 4) : 1 ≤ (values A i).card := card_pos.mpr ⟨z i, mem_values hz i⟩
  have l0 := size 0
  have l1 := size 1
  have l3 := size 3
  unfold coordinateExcess
  omega

theorem coordinate_excess_positive {A : Finset (Fin 4 → ℝ)} {t : Fin 4 → ℝ}
    (hA : ∀ z ∈ A, AffineRow t z) (inj : Function.Injective t) (many : 1 < A.card) :
    0 < coordinateExcess A := by
  classical
  obtain ⟨x, hx, y, hy, different⟩ := one_lt_card.mp many
  have projection : x 0 ≠ y 0 ∨ x 3 ≠ y 3 := by
    by_contra! same
    exact different (affine_row_pair_injective inj (hA x hx) (hA y hy) (by decide) same.1 same.2)
  have many_values (i : Fin 4) (h : x i ≠ y i) : 1 < (values A i).card := by
    exact one_lt_card.mpr ⟨x i, mem_values hx i, y i, mem_values hy i, h⟩
  unfold coordinateExcess
  rcases projection with h | h
  · have := many_values 0 h
    omega
  · have := many_values 3 h
    omega

#print axioms Erdos101FiniteAlphabet.cross_card_growth
#print axioms Erdos101FiniteAlphabet.coordinate_excess_doubles
#print axioms Erdos101FiniteAlphabet.coordinate_excess_positive

end Erdos101FiniteAlphabet
