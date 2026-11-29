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

private theorem no_nat_ap_of_gap {S : Finset ℕ} {k u distance cut gap : ℕ}
    (hCard : S.card = k) (hDistance : 0 < distance) (hGapSize : distance < gap)
    (hu : u ∈ S) (hv : u+distance ∈ S)
    (hGap : ∀ v ∈ S, v ≤ cut ∨ cut+gap ≤ v)
    (hLeft : ∃ v ∈ S, v ≤ cut) (hRight : ∃ v ∈ S, cut+gap ≤ v) :
    ¬ ∃ a e : ℕ, 0 < e ∧ ∀ i < k, a+i*e ∈ S := by
  classical
  rintro ⟨a, e, he, hProgression⟩
  let P := (range k).image (fun i => a+i*e)
  have hPI : Function.Injective (fun i : ℕ => a+i*e) := by
    intro i j hij
    exact mul_right_cancel₀ he.ne' (Nat.add_left_cancel hij)
  have hPC : P.card = k := by
    rw [show P = (range k).image (fun i => a+i*e) by rfl,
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
  obtain ⟨i, _, hFirst⟩ := hHit hu
  obtain ⟨j, _, hSecond⟩ := hHit hv
  have hDiff : i*e+distance=j*e := by omega
  have hDvd : e ∣ distance := (Nat.dvd_add_right (dvd_mul_left e i)).mp
    (hDiff.symm ▸ dvd_mul_left e j)
  have hSmall := Nat.le_of_dvd hDistance hDvd
  obtain ⟨l, hl, hlCut⟩ := hLeft
  obtain ⟨r, hr, hrCut⟩ := hRight
  obtain ⟨iLeft, _, hAtLeft⟩ := hHit hl
  obtain ⟨iRight, hiRight, hAtRight⟩ := hHit hr
  have hAllLow (t : ℕ) : t < k → a+t*e ≤ cut := by
    induction t with
    | zero =>
      intro _
      simp only [zero_mul, add_zero]
      omega
    | succ t ih =>
      intro ht
      have hPrevious := ih (by omega)
      have hUpper : a+(t+1)*e < cut+gap := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      exact (hGap _ (hProgression _ ht)).resolve_right (not_le_of_gt hUpper)
  have hContradiction := hAllLow _ hiRight
  omega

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
  · have hbTwo : 2 ≤ b := by dsimp [b]; omega
    refine no_nat_ap_of_gap (u := b+1) (distance := 1) (cut := b-1) (gap := 2)
      hCard (by decide) (by decide) hAdjacent₁ hAdjacent₂ ?_
      ⟨1, hOne, by omega⟩ ⟨b+1, hAdjacent₁, by omega⟩
    intro v hv
    have hDifferent : v ≠ b := fun he => hGap (he ▸ hv)
    omega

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

/-- At the first excluded interval length for the even-modulus lift,
the two alternating blocks give a distinct cyclic progression with no
natural progression of the same length. -/
theorem even_cyclic_ap_no_nat_ap_at_bound {m k : ℕ} (hk : 3 ≤ k) (hLarge : 3*k ≤ m) :
    let N := m + 2*((k-1)/2)
    ∃ S : Finset ℕ, S.card = k ∧ S ⊆ Icc 1 N ∧
      (∃ a d : ZMod (2*m), d ≠ 0 ∧
        (∀ i < k, a + (i : ZMod (2*m))*d ∈ S.image (fun n : ℕ => (n : ZMod (2*m)))) ∧
        Set.InjOn (fun i : ℕ => a + (i : ZMod (2*m))*d) {i | i < k}) ∧
      ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d ∈ S := by
  classical
  let n (i : ℕ) := 2*(i/2) + if i%2=0 then m else 1
  let S := (range k).image n
  let x (i : ℕ) : ℤ := (n i : ℤ)-1
  let d : ℤ := (m : ℤ)+1
  have hLow (i : ℕ) (hi : i < k) (hOdd : i%2 ≠ 0) : n i ≤ m-3 := by
    simp only [n, if_neg hOdd]
    omega
  have hHigh (i : ℕ) (hEven : i%2=0) : m ≤ n i := by
    simp [n, hEven]
  have hRange (i : ℕ) (hi : i < k) : 1 ≤ n i ∧ n i ≤ m+2*((k-1)/2) := by
    by_cases hEven : i%2=0 <;> simp only [n, hEven, if_true, if_false] <;> omega
  have hInject : Set.InjOn n (range k : Set ℕ) := by
    intro i hi j hj he
    have hiK := mem_range.mp hi
    have hjK := mem_range.mp hj
    by_cases hiE : i%2=0 <;> by_cases hjE : j%2=0
    · simp only [n, if_pos hiE, if_pos hjE] at he
      omega
    · have hI := hHigh i hiE
      have hJ := hLow j hjK hjE
      omega
    · have hI := hLow i hiK hiE
      have hJ := hHigh j hjE
      omega
    · simp only [n, if_neg hiE, if_neg hjE] at he
      omega
  have hCard : S.card = k := by
    rw [show S = (range k).image n by rfl, card_image_of_injOn hInject, card_range]
  have hMem (i : ℕ) (hi : i < k) : n i ∈ S := mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩
  have hOne : 1 ∈ S := by simpa [n] using hMem 1 (by omega)
  have hM : m ∈ S := by simpa [n] using hMem 0 (by omega)
  have hM2 : m+2 ∈ S := by simpa [n, Nat.add_comm] using hMem 2 (by omega)
  have hStep (i : ℕ) (_ : i+1 < k) :
      x (i+1)-x i=d ∨ x (i+1)-x i=d-((2*m : ℕ) : ℤ) := by
    by_cases hEven : i%2=0
    · have hNext : (i+1)%2 ≠ 0 := by omega
      have hDiv : (i+1)/2 = i/2 := by omega
      right
      simp only [n, x, d, if_pos hEven, if_neg hNext, hDiv, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one]
      omega
    · have hNext : (i+1)%2=0 := by omega
      have hDiv : (i+1)/2 = i/2+1 := by omega
      left
      simp only [n, x, d, if_neg hEven, if_pos hNext, hDiv, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one]
      omega
  have hCyclic := cast_progression_from_steps (p := 2*m) (d := d) hStep
  have hD : 0 < d ∧ d < ((2*m : ℕ) : ℤ) := by dsimp [d]; omega
  have hDNe : (d : ZMod (2*m)) ≠ 0 := by
    intro h
    have hResidue := (ZMod.intCast_eq_intCast_iff' d 0 (2*m)).mp (by simpa using h)
    rw [Int.emod_eq_of_lt hD.1.le hD.2, Int.zero_emod] at hResidue
    omega
  have hNth (i : ℕ) (hi : i < k) :
      (n i : ZMod (2*m)) = (x 0 : ZMod (2*m))+1+(i : ZMod (2*m))*(d : ZMod (2*m)) := by
    have hx : (n i : ℤ) = x i + 1 := by dsimp [x]; ring
    rw [← Int.cast_natCast, hx, Int.cast_add, Int.cast_one, hCyclic i hi]
    ring
  refine ⟨S, hCard, ?_, ⟨(x 0 : ZMod (2*m))+1, (d : ZMod (2*m)), hDNe, ?_, ?_⟩, ?_⟩
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact mem_Icc.mpr (hRange _ (mem_range.mp hi))
  · intro i hi
    exact mem_image.mpr ⟨n i, hMem i hi, hNth i hi⟩
  · intro i hi j hj he
    have hI : n i < 2*m := by have := (hRange i hi).2; omega
    have hJ : n j < 2*m := by have := (hRange j hj).2; omega
    have hEq : (n i : ZMod (2*m)) = (n j : ZMod (2*m)) :=
      (hNth i hi).trans (he.trans (hNth j hj).symm)
    have hValue := congrArg ZMod.val hEq
    rw [ZMod.val_natCast_of_lt hI, ZMod.val_natCast_of_lt hJ] at hValue
    exact hInject (mem_range.mpr hi) (mem_range.mpr hj) hValue
  · refine no_nat_ap_of_gap (u := m) (distance := 2) (cut := m-3) (gap := 3)
      hCard (by decide) (by decide) hM hM2 ?_
      ⟨1, hOne, by omega⟩ ⟨m, hM, by omega⟩
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    by_cases hEven : i%2=0
    · have := hHigh i hEven
      omega
    · exact Or.inl (hLow i (mem_range.mp hi) hEven)

#print axioms cyclic_ap_no_nat_ap_at_bound_distinct
#print axioms cyclic_ap_no_nat_ap_at_bound
#print axioms even_cyclic_ap_no_nat_ap_at_bound

end Erdos142ShortArc
