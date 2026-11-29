import AffineFrames

/-! Positive steps in a short natural interval as filtered field frames. -/

namespace Erdos142AffineThinning

open Finset

abbrev naturalStepAllowed {p : ℕ} (m : ℕ) (pair : ZMod p × ZMod p) : Prop :=
  pair.1.val < pair.2.val ∧ m ∣ pair.2.val-pair.1.val

private theorem val_in_set_of_cast_mem {p N : ℕ} (hGap : N < p)
    {A : Finset ℕ} (hA : A ⊆ Icc 1 N) {x : ZMod p}
    (hx : x ∈ A.image (fun a : ℕ => (a : ZMod p))) : x.val ∈ A := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  have haLt := (mem_Icc.mp (hA ha)).2.trans_lt hGap
  simpa only [ZMod.val_natCast_of_lt haLt] using ha

/-- If the modulus exceeds twice the interval length, filtered frames
with increasing lifts count exactly the natural three-term progressions. -/
theorem natural_triple_count_eq_frame_count {p N m : ℕ} [Fact p.Prime]
    (hGap : 2*N < p) {A : Finset ℕ} (hA : A ⊆ Icc 1 N) :
    ((A ×ˢ Icc 1 N).filter
      (fun z => z.1+z.2 ∈ A ∧ z.1+2*z.2 ∈ A ∧ m ∣ z.2)).card =
    ((frames (A.image (fun a : ℕ => (a : ZMod p))) 3).filter (naturalStepAllowed m)).card := by
  classical
  let src := (A ×ˢ Icc 1 N).filter
    (fun z => z.1+z.2 ∈ A ∧ z.1+2*z.2 ∈ A ∧ m ∣ z.2)
  let target := A.image (fun a : ℕ => (a : ZMod p))
  let dst := (frames target 3).filter (naturalStepAllowed m)
  let imagePair (z : ℕ × ℕ) : ZMod p × ZMod p := (z.1, (z.1+z.2 : ℕ))
  have hN : N < p := by omega
  have hSmall (a : ℕ) (ha : a ∈ A) : a < p := (mem_Icc.mp (hA ha)).2.trans_lt hN
  have hVal (z : ℕ × ℕ) (hz : z ∈ src) :
      (imagePair z).1.val = z.1 ∧ (imagePair z).2.val = z.1+z.2 := by
    obtain ⟨hPair, hMid, _, _⟩ := mem_filter.mp hz
    exact ⟨ZMod.val_natCast_of_lt (hSmall _ (mem_product.mp hPair).1),
      ZMod.val_natCast_of_lt (hSmall _ hMid)⟩
  change src.card = dst.card
  refine card_nbij imagePair ?_ ?_ ?_
  · intro z hz
    obtain ⟨hPair, hMid, hLast, hd⟩ := mem_filter.mp hz
    obtain ⟨ha, hdRange⟩ := mem_product.mp hPair
    have hdPos : 0 < z.2 := (mem_Icc.mp hdRange).1
    obtain ⟨hL, hR⟩ := hVal z hz
    have hDifferent : (imagePair z).1 ≠ (imagePair z).2 := by
      intro h
      have hEq := congrArg ZMod.val h
      omega
    have hframe : imagePair z ∈ frames target 3 := by
      refine mem_frames.mpr ⟨mem_image.mpr ⟨z.1,ha,rfl⟩,
        mem_image.mpr ⟨z.1+z.2,hMid,rfl⟩, hDifferent, fun i hi => ?_⟩
      have hStep : (imagePair z).1 + (i : ZMod p)*((imagePair z).2-(imagePair z).1) =
          (↑(z.1+i*z.2) : ZMod p) := by
        simp only [imagePair, Nat.cast_add, Nat.cast_mul]
        ring
      rw [hStep]
      apply mem_image.mpr
      refine ⟨_, ?_, rfl⟩
      have hCases : i=0 ∨ i=1 ∨ i=2 := by omega
      rcases hCases with rfl | rfl | rfl
      · simpa using ha
      · simpa using hMid
      · exact hLast
    refine mem_filter.mpr ⟨hframe, ?_⟩
    change (imagePair z).1.val < (imagePair z).2.val ∧
      m ∣ (imagePair z).2.val-(imagePair z).1.val
    rw [hL, hR]
    exact ⟨by omega, by simpa using hd⟩
  · intro z hz w hw he
    have hx := congrArg (fun p : ZMod p × ZMod p => p.1.val) he
    have hy := congrArg (fun p : ZMod p × ZMod p => p.2.val) he
    have hz' := hVal z hz
    have hw' := hVal w hw
    change (imagePair z).1.val = (imagePair w).1.val at hx
    change (imagePair z).2.val = (imagePair w).2.val at hy
    rw [hz'.1, hw'.1] at hx
    rw [hz'.2, hw'.2] at hy
    exact Prod.ext hx (by omega)
  · intro pair hPair
    obtain ⟨hf, hAllowed⟩ := mem_filter.mp hPair
    obtain ⟨hFirst, hSecond, _, hTerms⟩ := mem_frames.mp hf
    let a := pair.1.val
    let d := pair.2.val-pair.1.val
    have ha : a ∈ A := val_in_set_of_cast_mem hN hA hFirst
    have hb : pair.2.val ∈ A := val_in_set_of_cast_mem hN hA hSecond
    have hDpos : 0 < d := Nat.sub_pos_of_lt hAllowed.1
    have hEnd : a+d = pair.2.val := by dsimp [a,d]; omega
    have hbN := (mem_Icc.mp (hA hb)).2
    have hdN : d ≤ N := by dsimp [d]; omega
    have hx : (a : ZMod p) = pair.1 := ZMod.natCast_zmod_val _
    have hy : ((a+d : ℕ) : ZMod p) = pair.2 := by rw [hEnd, ZMod.natCast_zmod_val]
    have hThird : pair.1 + ((2 : ℕ) : ZMod p) * (pair.2-pair.1) ∈ target := hTerms 2 (by decide)
    have hEq : ((a+2*d : ℕ) : ZMod p) =
        pair.1 + ((2 : ℕ) : ZMod p) * (pair.2-pair.1) := by
      rw [← hx, ← hy]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hLast : a+2*d ∈ A := by
      have hCast : ((a+2*d : ℕ) : ZMod p) ∈ target := by
        rw [hEq]
        exact hThird
      have hSmall : a+2*d < p := by omega
      have hv := val_in_set_of_cast_mem hN hA hCast
      simpa only [ZMod.val_natCast_of_lt hSmall] using hv
    have hMid : a+d ∈ A := by rwa [hEnd]
    refine ⟨(a,d), mem_filter.mpr ⟨mem_product.mpr ⟨ha, mem_Icc.mpr ⟨hDpos,hdN⟩⟩,
      hMid,hLast,hAllowed.2⟩,Prod.ext hx hy⟩

#print axioms natural_triple_count_eq_frame_count

end Erdos142AffineThinning
