import AffineChain

/-! Exact local exclusion counts for a fixed successor-chain multiplier. -/

namespace Erdos1052ChainResidues

open Finset Function

noncomputable def forbidden {p : ℕ} [Fact p.Prime] (a : ZMod p) (length : ℕ) :
    Finset (ZMod p) := by
  classical
  exact univ.filter (fun x => ∃ j ∈ range length, (jump a)^[j] x=0)

theorem mem_forbidden {p : ℕ} [Fact p.Prime] {a x : ZMod p} {length : ℕ} :
    x ∈ forbidden a length ↔ ∃ j : ℕ, j<length ∧ (jump a)^[j] x=0 := by
  classical
  simp [forbidden]

/-- A fixed length is admissible at a prime unless the multiplier reduces
to one and the translation has room to visit every residue. -/
theorem local_admissibility {p : ℕ} [Fact p.Prime] (a : ZMod p) (length : ℕ) :
    (∃ x : ZMod p, ∀ j < length, (jump a)^[j] x ≠ 0) ↔ a ≠ 1 ∨ length < p := by
  by_cases ha : a = 1
  · subst a
    constructor
    · rintro ⟨x,hx⟩
      right
      by_contra! hLength
      have hj : x.val < length := (ZMod.val_lt x).trans_le hLength
      exact hx x.val hj (by rw [iterate_one,ZMod.natCast_zmod_val,sub_self])
    · rintro (hBad | hLength)
      · exact (hBad rfl).elim
      · refine ⟨(length : ZMod p),?_⟩
        intro j hj hZero
        rw [iterate_one,sub_eq_zero] at hZero
        have hVal := congrArg ZMod.val hZero
        rw [ZMod.val_natCast_of_lt hLength,ZMod.val_natCast_of_lt (hj.trans hLength)] at hVal
        omega
  · exact ⟨fun _ => Or.inl ha,fun _ => ⟨(a-1)⁻¹,fun j _ => fixed_point_avoids_zero ha j⟩⟩

theorem forbidden_translation_card {p : ℕ} [Fact p.Prime] (length : ℕ) :
    (forbidden (1 : ZMod p) length).card = min length p := by
  have hImage : forbidden (1 : ZMod p) length =
      (range length).image (fun j : ℕ => (j : ZMod p)) := by
    ext x
    rw [mem_forbidden,mem_image]
    simp only [iterate_one,sub_eq_zero,mem_range]
    exact exists_congr (fun _ => and_congr_right (fun _ => eq_comm))
  by_cases hL : length ≤ p
  · have hCard : ((range length).image (fun j : ℕ => (j : ZMod p))).card = (range length).card := by
      apply card_image_of_injOn
      intro j hj k hk he
      have hjLt := (mem_range.mp hj).trans_le hL
      have hkLt := (mem_range.mp hk).trans_le hL
      simpa only [ZMod.val_natCast_of_lt hjLt,ZMod.val_natCast_of_lt hkLt] using congrArg ZMod.val he
    rw [hImage,hCard,card_range,min_eq_left hL]
  · have hFull : forbidden (1 : ZMod p) length = univ := by
      ext x
      simp only [mem_univ,iff_true,mem_forbidden]
      exact ⟨x.val, (ZMod.val_lt x).trans_le (by omega),
        by rw [iterate_one,ZMod.natCast_zmod_val,sub_self]⟩
    rw [hFull,card_univ,ZMod.card,min_eq_right (by omega)]

private theorem card_power_image {M : Type*} [Monoid M] [DecidableEq M]
    (a : M) (length : ℕ) (ha : 0 < orderOf a) :
    ((range length).image (fun j => a^j)).card = min length (orderOf a) := by
  let m := min length (orderOf a)
  have hImage : (range length).image (fun j => a^j) = (range m).image (fun j => a^j) := by
    apply le_antisymm
    · intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      by_cases hL : length ≤ orderOf a
      · exact mem_image.mpr ⟨j,by simpa only [m,min_eq_left hL] using hj,rfl⟩
      · have hMod : j%orderOf a < orderOf a := Nat.mod_lt j ha
        exact mem_image.mpr ⟨j%orderOf a,mem_range.mpr
          (by simpa [m,min_eq_right (show orderOf a ≤ length by omega)] using hMod),
          pow_mod_orderOf a j⟩
    · apply image_subset_image
      exact range_mono (min_le_left _ _)
  have hInj : Set.InjOn (fun j => a^j) ↑(range m) := by
    intro j hj k hk he
    have hjLt := (mem_range.mp hj).trans_le (min_le_right length (orderOf a))
    have hkLt := (mem_range.mp hk).trans_le (min_le_right length (orderOf a))
    have hMod := ((orderOf_pos_iff.mp ha).pow_inj_mod).mp he
    simpa only [Nat.mod_eq_of_lt hjLt,Nat.mod_eq_of_lt hkLt] using hMod
  calc
    _ = ((range m).image (fun j => a^j)).card := congrArg Finset.card hImage
    _ = (range m).card := card_image_of_injOn hInj
    _ = _ := card_range m

/-- For a nontrivial nonzero multiplier, the forbidden starts have
exactly as many distinct values as the first length powers. -/
theorem forbidden_multiplicative_card {p : ℕ} [h : Fact p.Prime]
    {a : ZMod p} (ha : a ≠ 1) (ha0 : a ≠ 0) (length : ℕ) :
    (forbidden a length).card = min length (orderOf a) := by
  let c := (a-1)⁻¹
  let powers := (range length).image (fun j => a^j)
  let root := fun z : ZMod p => c-c/z
  have hImage : forbidden a length = powers.image root := by
    ext x
    rw [mem_forbidden,show powers.image root = (range length).image (fun j => root (a^j)) by
      simp only [powers,image_image,Function.comp_def],mem_image]
    simp only [mem_range,iterate_eq_zero_iff ha ha0]
    exact exists_congr (fun j => and_congr_right (fun _ => by simp only [root,c,eq_comm]))
  have hInj : Set.InjOn root ↑powers := by
    intro u _ v _ hSame
    have hSame' : c/u=c/v := by
      dsimp only [root] at hSame
      linear_combination -hSame
    have hc : c ≠ 0 := inv_ne_zero (sub_ne_zero.mpr ha)
    have hInv : u⁻¹=v⁻¹ :=
      mul_left_cancel₀ hc (by simpa only [div_eq_mul_inv] using hSame')
    simpa only [inv_inv] using congrArg Inv.inv hInv
  have hDvd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha0)
  have hOrder : 0 < orderOf a := by
    by_contra! hn
    have hp := h.out.two_le
    obtain ⟨k,hk⟩ := hDvd
    rw [show orderOf a=0 by omega,zero_mul] at hk
    omega
  rw [hImage,card_image_of_injOn hInj]
  exact card_power_image a length hOrder

#print axioms local_admissibility
#print axioms forbidden_translation_card
#print axioms forbidden_multiplicative_card

end Erdos1052ChainResidues
