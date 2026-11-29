import Mathlib

/-! Sharp lower bounds on the span of a wrapping progression in a short interval. -/

namespace Erdos142ShortArc

private theorem two_step_of_wrapping {p d L : ℤ} {k : ℕ} {x : ℕ → ℤ}
    (hShort : 3*L < 2*p)
    (hX : ∀ i < k, 0 ≤ x i ∧ x i ≤ L)
    (hStep : ∀ i, i+1 < k → x (i+1)-x i=d ∨ x (i+1)-x i=d-p)
    (hWrap : (∃ i, i+1 < k ∧ x (i+1)-x i=d) ∧
      (∃ j, j+1 < k ∧ x (j+1)-x j=d-p)) :
    ∀ r : ℕ, r+2 < k → x (r+2) = x r + (2*d-p) := by
  obtain ⟨i,hi,hiStep⟩ := hWrap.1
  obtain ⟨j,hj,hjStep⟩ := hWrap.2
  have hdL : d ≤ L := by
    have h₁ := (hX i (by omega)).1
    have h₂ := (hX (i+1) hi).2
    omega
  have hOtherL : p-d ≤ L := by
    have h₁ := (hX j (by omega)).2
    have h₂ := (hX (j+1) hj).1
    omega
  intro r hr
  have hFirst := hStep r (by omega)
  have hSecond := hStep (r+1) (by omega)
  rw [show (r+1)+1=r+2 by omega] at hSecond
  have hFrom := hX r (by omega)
  have hTo := hX (r+2) hr
  rcases hFirst with h₁ | h₁ <;> rcases hSecond with h₂ | h₂ <;> omega

private theorem span_of_wrapping_oriented_exact {p d L : ℤ} {k : ℕ} {x : ℕ → ℤ}
    (hShort : 3*L < 2*p) (hk : 3 ≤ k)
    (hX : ∀ i < k, 0 ≤ x i ∧ x i ≤ L)
    (hStep : ∀ i, i+1 < k → x (i+1)-x i=d ∨ x (i+1)-x i=d-p)
    (hWrap : (∃ i, i+1 < k ∧ x (i+1)-x i=d) ∧
      (∃ j, j+1 < k ∧ x (j+1)-x j=d-p)) :
    d + (((k-1)/2 - 1 : ℕ) : ℤ)*(2*d-p) ≤ L := by
  have hTwo := two_step_of_wrapping hShort hX hStep hWrap
  have hIter (r m : ℕ) (hm : r+2*m < k) :
      x (r+2*m)=x r+(m : ℤ)*(2*d-p) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show r+2*(m+1)=r+2*m+2 by omega,hTwo _ (by omega),ih (by omega),Nat.cast_succ]
      ring
  let m := (k-1)/2
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hEvenIndex : 2*m < k := by dsimp [m]; omega
  have hOddIndex : 1+2*(m-1) < k := by omega
  change d + (((m-1 : ℕ) : ℤ))*(2*d-p) ≤ L
  have hAtZero := hStep 0 (by omega)
  simp only [zero_add] at hAtZero
  rcases hAtZero with hFirst | hFirst
  · have hOdd := hIter 1 (m-1) hOddIndex
    have hMax := (hX (1+2*(m-1)) hOddIndex).2
    have hMin := (hX 0 (by omega)).1
    omega
  · have hEven := hIter 0 m (by simpa only [zero_add] using hEvenIndex)
    simp only [zero_add] at hEven
    have hMax := (hX (2*m) hEvenIndex).2
    have hMin := (hX 1 (by omega)).1
    have hMulEq : (m:ℤ)*(2*d-p) = ((m-1 : ℕ) : ℤ)*(2*d-p)+(2*d-p) := by
      have hCast : (m:ℤ) = ((m-1 : ℕ) : ℤ)+1 := by omega
      conv_lhs => rw [hCast]
      ring
    rw [hMulEq] at hEven
    omega

/-- For both parities of the modulus, retain the larger step magnitude
and the exact distance moved every two terms. -/
theorem span_of_wrapping_exact {p d L : ℤ} {k : ℕ} {x : ℕ → ℤ}
    (hShort : 3*L < 2*p) (hk : 3 ≤ k)
    (hX : ∀ i < k, 0 ≤ x i ∧ x i ≤ L)
    (hStep : ∀ i, i+1 < k → x (i+1)-x i=d ∨ x (i+1)-x i=d-p)
    (hWrap : (∃ i, i+1 < k ∧ x (i+1)-x i=d) ∧
      (∃ j, j+1 < k ∧ x (j+1)-x j=d-p)) :
    let step := max d (p-d)
    step + (((k-1)/2 - 1 : ℕ) : ℤ)*(2*step-p) ≤ L := by
  by_cases h : p-d ≤ d
  · simpa only [max_eq_left h] using span_of_wrapping_oriented_exact hShort hk hX hStep hWrap
  let y := fun r => L-x r
  have hy (r : ℕ) (hr : r < k) : 0 ≤ y r ∧ y r ≤ L := by
    dsimp [y]
    have := hX r hr
    omega
  have hyStep (i : ℕ) (hi : i+1 < k) : y (i+1)-y i=p-d ∨ y (i+1)-y i=(p-d)-p := by
    dsimp [y]
    rcases hStep i hi with h₁ | h₂
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  obtain ⟨i,hi,hI⟩ := hWrap.1
  obtain ⟨j,hj,hJ⟩ := hWrap.2
  have hyWrap : (∃ i, i+1 < k ∧ y (i+1)-y i=p-d) ∧
      (∃ j, j+1 < k ∧ y (j+1)-y j=(p-d)-p) :=
    ⟨⟨j,hj,by dsimp [y]; omega⟩,⟨i,hi,by dsimp [y]; omega⟩⟩
  simpa only [max_eq_right (by omega : d ≤ p-d)] using
    span_of_wrapping_oriented_exact hShort hk hy hyStep hyWrap

/-- The odd-modulus bound in spans shorter than two thirds of the modulus. -/
theorem span_of_wrapping {p d L : ℤ} {k : ℕ} {x : ℕ → ℤ}
    (hp : Odd p) (hShort : 3*L < 2*p) (hk : 3 ≤ k)
    (hX : ∀ i < k, 0 ≤ x i ∧ x i ≤ L)
    (hStep : ∀ i, i+1 < k → x (i+1)-x i=d ∨ x (i+1)-x i=d-p)
    (hWrap : (∃ i, i+1 < k ∧ x (i+1)-x i=d) ∧
      (∃ j, j+1 < k ∧ x (j+1)-x j=d-p)) :
    (p-1)/2 + (((k-1)/2 : ℕ) : ℤ) ≤ L := by
  let step := max d (p-d)
  let pairs := (k-1)/2
  have hPairs : 1 ≤ pairs := by dsimp [pairs]; omega
  have hLeft : d ≤ step := le_max_left _ _
  have hRight : p-d ≤ step := le_max_right _ _
  have hDelta : 1 ≤ 2*step-p := by obtain ⟨u,hu⟩ := hp; omega
  have hScale := mul_le_mul_of_nonneg_left hDelta
    (show 0 ≤ ((pairs-1 : ℕ) : ℤ) by positivity)
  have hSpan : step + (((pairs-1 : ℕ) : ℤ))*(2*step-p) ≤ L :=
    span_of_wrapping_exact hShort hk hX hStep hWrap
  obtain ⟨u,hu⟩ := hp
  change (p-1)/2 + (pairs : ℤ) ≤ L
  rw [mul_one] at hScale
  omega

/-- An even modulus excludes the zero two-step displacement as soon as
the first and third representatives are distinct. -/
theorem span_of_even_wrapping {m d L : ℤ} {k : ℕ} {x : ℕ → ℤ}
    (hShort : 3*L < 4*m) (hk : 3 ≤ k) (hDistinct : x 2 ≠ x 0)
    (hX : ∀ i < k, 0 ≤ x i ∧ x i ≤ L)
    (hStep : ∀ i, i+1 < k → x (i+1)-x i=d ∨ x (i+1)-x i=d-2*m)
    (hWrap : (∃ i, i+1 < k ∧ x (i+1)-x i=d) ∧
      (∃ j, j+1 < k ∧ x (j+1)-x j=d-2*m)) :
    m + 2*(((k-1)/2 : ℕ) : ℤ) - 1 ≤ L := by
  have hShort' : 3*L < 2*(2*m) := by omega
  have hTwo := two_step_of_wrapping hShort' hX hStep hWrap 0 (by omega)
  simp only [zero_add] at hTwo
  have hNe : d ≠ m := by
    intro h
    exact hDistinct (by omega)
  let step := max d (2*m-d)
  let pairs := (k-1)/2
  have hPairs : 1 ≤ pairs := by dsimp [pairs]; omega
  have hLeft : d ≤ step := le_max_left _ _
  have hRight : 2*m-d ≤ step := le_max_right _ _
  have hMin : m + 1 ≤ step := by omega
  have hDelta : 2 ≤ 2*step - 2*m := by omega
  have hScale := mul_le_mul_of_nonneg_left hDelta
    (show 0 ≤ ((pairs-1 : ℕ) : ℤ) by positivity)
  have hSpan : step + (((pairs-1 : ℕ) : ℤ))*(2*step-2*m) ≤ L :=
    span_of_wrapping_exact hShort' hk hX hStep hWrap
  change m + 2*(pairs : ℤ) - 1 ≤ L
  omega

#print axioms span_of_wrapping_exact
#print axioms span_of_even_wrapping

private theorem constant_step {k : ℕ} {x : ℕ → ℤ} {e : ℤ}
    (h : ∀ i, i+1 < k → x (i+1)-x i=e) : ∀ i < k, x i=x 0+(i:ℤ)*e := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have h₁ := h i hi
    have h₂ := ih (by omega)
    rw [Nat.cast_succ]
    linear_combination h₁+h₂

/-- If the two representatives cannot both occur, there is one
nonzero step for all successive differences. -/
theorem constant_step_of_no_wrapping {p d : ℤ} {k : ℕ} {x : ℕ → ℤ}
    (hd : 0 < d) (hdp : d < p)
    (hStep : ∀ i, i+1 < k → x (i+1)-x i=d ∨ x (i+1)-x i=d-p)
    (hNoWrap : ¬ ((∃ i, i+1 < k ∧ x (i+1)-x i=d) ∧
      (∃ j, j+1 < k ∧ x (j+1)-x j=d-p))) :
    ∃ e : ℤ, e ≠ 0 ∧ ∀ i < k, x i=x 0+(i:ℤ)*e := by
  by_cases hPos : ∃ i, i+1 < k ∧ x (i+1)-x i=d
  · refine ⟨d,hd.ne',constant_step fun i hi => ?_⟩
    exact (hStep i hi).resolve_right (fun hNeg => hNoWrap ⟨hPos,i,hi,hNeg⟩)
  · refine ⟨d-p,sub_ne_zero.mpr hdp.ne,constant_step fun i hi => ?_⟩
    exact (hStep i hi).resolve_left (fun he => hPos ⟨i,hi,he⟩)

/-- In a shorter interval a modular step cannot change its integer
representative. -/
theorem constant_step_of_short_arc {p d L : ℤ} {k : ℕ} {x : ℕ → ℤ}
    (hp : Odd p) (hd : 0 < d) (hdp : d < p) (hk : 3 ≤ k)
    (hShort : 3*L < 2*p) (hBound : L < (p-1)/2 + (((k-1)/2 : ℕ) : ℤ))
    (hX : ∀ i < k, 0 ≤ x i ∧ x i ≤ L)
    (hStep : ∀ i, i+1 < k → x (i+1)-x i=d ∨ x (i+1)-x i=d-p) :
    ∃ e : ℤ, e ≠ 0 ∧ ∀ i < k, x i=x 0+(i:ℤ)*e := by
  have hNoWrap : ¬ ((∃ i, i+1 < k ∧ x (i+1)-x i=d) ∧
      (∃ j, j+1 < k ∧ x (j+1)-x j=d-p)) :=
    fun h => hBound.not_ge (span_of_wrapping hp hShort hk hX hStep h)
  exact constant_step_of_no_wrapping hd hdp hStep hNoWrap

/-- The representatives alternating between the two blocks at the sharp span. -/
def alternatingRepresentatives (p : ℤ) (i : ℕ) : ℤ :=
  (i/2 : ℕ) + if i%2=0 then (p-1)/2 else 0

theorem alternating_representatives_spec (p : ℤ) (hp : Odd p) (hp3 : 3 ≤ p)
    (k : ℕ) (hk : 3 ≤ k) :
    let L := (p-1)/2 + (((k-1)/2 : ℕ) : ℤ)
    let d := (p+1)/2
    let x := alternatingRepresentatives p
    (∀ i < k, 0 ≤ x i ∧ x i ≤ L) ∧
      (∀ i < k, x i ≤ (((k - 1) / 2 : ℕ) : ℤ) ∨ (p - 1) / 2 ≤ x i) ∧
      (∀ i, i+1 < k → x (i+1)-x i=d ∨ x (i+1)-x i=d-p) ∧
      (x 2-x 1=d) ∧ (x 1-x 0=d-p) ∧ x 1=0 ∧ x (2*((k-1)/2))=L := by
  let x := alternatingRepresentatives p
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    by_cases h : i%2=0 <;> simp only [alternatingRepresentatives,h,if_pos] <;> omega
  · intro i hi
    by_cases h : i % 2 = 0
    · exact Or.inr (by dsimp [x,alternatingRepresentatives]; rw [if_pos h]; omega)
    · exact Or.inl (by dsimp [x,alternatingRepresentatives]; rw [if_neg h]; omega)
  · intro i _
    by_cases h : i%2=0
    · have hNext : (i+1)%2≠0 := by omega
      exact Or.inr (by dsimp [x,alternatingRepresentatives]; rw [if_pos h,if_neg hNext]; obtain ⟨u,hu⟩ := hp; omega)
    · have hNext : (i+1)%2=0 := by omega
      exact Or.inl (by dsimp [x,alternatingRepresentatives]; rw [if_neg h,if_pos hNext]; obtain ⟨u,hu⟩ := hp; omega)
  · dsimp [x,alternatingRepresentatives]
    norm_num
    obtain ⟨u,hu⟩ := hp
    omega
  · dsimp [x,alternatingRepresentatives]
    norm_num
    obtain ⟨u,hu⟩ := hp
    omega
  · simp [alternatingRepresentatives]
  · dsimp [x,alternatingRepresentatives]
    have hEven : 2*((k-1)/2)%2=0 := by omega
    rw [if_pos hEven]
    omega

/-- The span bound is attained by alternating between two adjacent
integer progressions. -/
theorem alternating_example (p : ℤ) (hp : Odd p) (hp3 : 3 ≤ p)
    (k : ℕ) (hk : 3 ≤ k) :
    let L := (p-1)/2 + (((k-1)/2 : ℕ) : ℤ)
    let d := (p+1)/2
    ∃ x : ℕ → ℤ, (∀ i < k, 0 ≤ x i ∧ x i ≤ L) ∧
      (∀ i < k, x i ≤ (((k - 1) / 2 : ℕ) : ℤ) ∨ (p - 1) / 2 ≤ x i) ∧
      (∀ i, i+1 < k → x (i+1)-x i=d ∨ x (i+1)-x i=d-p) ∧
      (x 2-x 1=d) ∧ (x 1-x 0=d-p) ∧ x 1=0 ∧ x (2*((k-1)/2))=L := by
  exact ⟨alternatingRepresentatives p, alternating_representatives_spec p hp hp3 k hk⟩

#print axioms constant_step_of_short_arc
#print axioms alternating_example

end Erdos142ShortArc
