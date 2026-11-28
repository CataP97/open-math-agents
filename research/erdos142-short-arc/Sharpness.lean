import ShortArc

/-! Counterexamples at the sharp span for all admissible distinct lengths. -/

namespace Erdos142ShortArc

open Finset

private theorem cast_progression_from_steps {p k : ℕ} {d : ℤ} {x : ℕ → ℤ}
    (hStep : ∀ i, i+1 < k → x (i+1)-x i=d ∨ x (i+1)-x i=d-(p : ℤ)) :
    ∀ i < k, (x i : ZMod p) = (x 0 : ZMod p) + (i : ZMod p) * (d : ZMod p) := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have hNext : (x (i+1) : ZMod p) = (x i : ZMod p) + (d : ZMod p) := by
      rcases hStep i hi with hPos | hNeg
      · have hEq : x (i+1) = x i+d := by omega
        rw [hEq, Int.cast_add]
      · have hEq : x (i+1) = x i+d-(p : ℤ) := by omega
        rw [hEq, Int.cast_sub, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, sub_zero]
    rw [hNext, ih (by omega), Nat.cast_succ]
    ring

/-- At the sharp span, the alternating progression gives a cyclic
progression in a set with no natural progression of that length. -/
theorem cyclic_ap_no_nat_ap_at_bound_distinct {p k : ℕ} (hp : Odd p)
    (hk : 3 ≤ k) (hkP : k+2 ≤ p) :
    let N := (p-1)/2 + (k-1)/2 + 1
    ∃ S : Finset ℕ, S.card = k ∧ S ⊆ Finset.Icc 1 N ∧
      (∃ a d : ZMod p, d ≠ 0 ∧
        (∀ i < k, a + (i : ZMod p)*d ∈ S.image (fun n : ℕ => (n : ZMod p))) ∧
        Set.InjOn (fun i : ℕ => a + (i : ZMod p)*d) {i | i < k}) ∧
      ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d ∈ S := by
  classical
  let b := (p-1)/2
  let m := (k-1)/2
  let x := alternatingRepresentatives (p : ℤ)
  let n (i : ℕ) := i/2 + if i%2=0 then b+1 else 1
  let S := (range k).image n
  let q : ℤ := ((p : ℤ)+1)/2
  have hpMod := Nat.odd_iff.mp hp
  have hpInt : Odd (p : ℤ) := by
    obtain ⟨u, hu⟩ := hp
    exact ⟨u, by exact_mod_cast hu⟩
  have hb : (b : ℤ) = ((p : ℤ)-1)/2 := by dsimp [b]; omega
  have hBase : p = 2*b+1 := by dsimp [b]; omega
  have hCast (i : ℕ) : (n i : ℤ) = x i+1 := by
    by_cases h : i%2=0
    · simp only [n, x, alternatingRepresentatives, h, if_pos, Nat.cast_add, Nat.cast_one, hb]
      ring
    · simp [n, x, alternatingRepresentatives, h]
  have hOddBounds (i : ℕ) (hi : i < k) (hOdd : i%2 ≠ 0) : n i < b := by
    simp only [n, if_neg hOdd]
    omega
  have hEvenBounds (i : ℕ) (hEven : i%2=0) : b+1 ≤ n i := by
    simp only [n, if_pos hEven]
    omega
  have hInject : Set.InjOn n (range k : Set ℕ) := by
    intro i hi j hj he
    have hiK := mem_range.mp hi
    have hjK := mem_range.mp hj
    by_cases hiE : i%2=0 <;> by_cases hjE : j%2=0
    · simp only [n, if_pos hiE, if_pos hjE] at he
      omega
    · have hiB := hEvenBounds i hiE
      have hjB := hOddBounds j hjK hjE
      omega
    · have hiB := hOddBounds i hiK hiE
      have hjB := hEvenBounds j hjE
      omega
    · simp only [n, if_neg hiE, if_neg hjE] at he
      omega
  have hCard : S.card = k := by rw [show S = (range k).image n by rfl, card_image_of_injOn hInject, card_range]
  have hInS (i : ℕ) (hi : i < k) : n i ∈ S := mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩
  have hOne : 1 ∈ S := by simpa [n] using hInS 1 (by omega)
  have hAdjacent₁ : b+1 ∈ S := by simpa [n] using hInS 0 (by omega)
  have hAdjacent₂ : b+2 ∈ S := by
    have hEq : n 2 = b+2 := by dsimp [n]; omega
    exact hEq ▸ hInS 2 (by omega)
  have hGap : b ∉ S := by
    intro h
    obtain ⟨i, hi, he⟩ := mem_image.mp h
    by_cases hEven : i%2=0
    · have hBound := hEvenBounds i hEven
      omega
    · have hBound := hOddBounds i (mem_range.mp hi) hEven
      omega
  have hBounds (i) (hi : i < k) : 1 ≤ n i ∧ n i ≤ b+m+1 := by
    by_cases he : i%2=0
    · simp only [n, if_pos he]
      dsimp [m]
      omega
    · simp only [n, if_neg he]
      dsimp [m]
      omega
  refine ⟨S, hCard, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact mem_Icc.mpr (hBounds i (mem_range.mp hi))
  · obtain ⟨_, _, hStep, _, _, _, _⟩ :=
      alternating_representatives_spec (p : ℤ) hpInt (by omega) k hk
    have hProgression := cast_progression_from_steps (p := p) (d := q) (x := x) hStep
    have hq : 0 < q ∧ q < (p : ℤ) := by dsimp [q]; omega
    have hqNe : (q : ZMod p) ≠ 0 := by
      intro h
      have hResidue := (ZMod.intCast_eq_intCast_iff' q 0 p).mp (by simpa using h)
      rw [Int.emod_eq_of_lt hq.1.le hq.2, Int.zero_emod] at hResidue
      omega
    have hEqual (i : ℕ) (hi : i < k) :
        (n i : ZMod p) = (x 0 : ZMod p)+1+(i : ZMod p)*(q : ZMod p) := by
      rw [← Int.cast_natCast, hCast i, Int.cast_add, Int.cast_one, hProgression i hi]
      ring
    refine ⟨(x 0 : ZMod p)+1, (q : ZMod p), hqNe, ?_, ?_⟩
    · intro i hi
      exact mem_image.mpr ⟨n i, hInS i hi, hEqual i hi⟩
    · intro i hi j hj h
      have hiP : n i < p := by
        have hN := (hBounds i hi).2
        dsimp [m] at hN
        omega
      have hjP : n j < p := by
        have hN := (hBounds j hj).2
        dsimp [m] at hN
        omega
      have hCastEq : (n i : ZMod p) = (n j : ZMod p) := (hEqual i hi).trans (h.trans (hEqual j hj).symm)
      have hNatEq := congrArg ZMod.val hCastEq
      rw [ZMod.val_natCast_of_lt hiP, ZMod.val_natCast_of_lt hjP] at hNatEq
      exact hInject (mem_range.mpr hi) (mem_range.mpr hj) hNatEq
  · rintro ⟨a, e, he, hProgression⟩
    let P := (range k).image (fun i => a+i*e)
    have hPI : Function.Injective (fun i : ℕ => a+i*e) := by
      intro i j hij
      exact mul_right_cancel₀ he.ne' (Nat.add_left_cancel hij)
    have hPC : P.card = k := by rw [show P = (range k).image (fun i => a+i*e) by rfl,
      card_image_of_injective _ hPI, card_range]
    have hSub : P ⊆ S := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
      exact hProgression i (mem_range.mp hi)
    have hEqual : P = S := eq_of_subset_of_card_le hSub (by rw [hCard, hPC])
    have hHit {v} (hv : v ∈ S) : ∃ i, i < k ∧ a+i*e=v := by
      rw [← hEqual] at hv
      obtain ⟨i, hi, heq⟩ := mem_image.mp hv
      exact ⟨i, mem_range.mp hi, heq⟩
    obtain ⟨i, hi, hFirst⟩ := hHit hAdjacent₁
    obtain ⟨j, _, hSecond⟩ := hHit hAdjacent₂
    have hdEq : i*e+1=j*e := by omega
    have hOneDvd : e ∣ 1 := (Nat.dvd_add_right (dvd_mul_left e i)).mp
      (hdEq.symm ▸ dvd_mul_left e j)
    have heOne : e = 1 := Nat.dvd_one.mp hOneDvd
    obtain ⟨r, _, hLeast⟩ := hHit hOne
    rw [heOne, mul_one] at hFirst hLeast
    have hbPos : 1 ≤ b := by omega
    have hIdx : b-a < k := by omega
    have hBack : a+(b-a)*e=b := by rw [heOne, mul_one]; omega
    exact hGap (hBack ▸ hProgression (b-a) hIdx)

/-- The original short-arc version follows from the distinct example. -/
theorem cyclic_ap_no_nat_ap_at_bound {p k : ℕ} (hp : Odd p) (hp7 : 7 ≤ p)
    (hk : 3 ≤ k) (hShort : 3 * ((p - 1) / 2 + (k - 1) / 2) < 2 * p) :
    let N := (p - 1) / 2 + (k - 1) / 2 + 1
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
      (∃ a d : ZMod p, d ≠ 0 ∧
        ∀ i < k, a + (i : ZMod p) * d ∈ S.image (fun n : ℕ => (n : ZMod p))) ∧
      ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  have hpMod := Nat.odd_iff.mp hp
  have hkP : k+2 ≤ p := by omega
  obtain ⟨S, _, hSub, ⟨a, d, hd, hMod, _⟩, hNo⟩ := cyclic_ap_no_nat_ap_at_bound_distinct hp hk hkP
  exact ⟨S, hSub, ⟨a, d, hd, hMod⟩, hNo⟩

#print axioms cyclic_ap_no_nat_ap_at_bound_distinct
#print axioms cyclic_ap_no_nat_ap_at_bound

end Erdos142ShortArc
