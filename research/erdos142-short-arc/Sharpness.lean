import ShortArc

namespace Erdos142ShortArc

/-- Each progression of at least three terms in two sufficiently separated
intervals must fit wholly in one of them, so its length is at most the
number of integers in one interval. -/
private theorem no_long_ap_in_separated_intervals {S : Finset ℕ} {m b k : ℕ}
    (hGap : 2 * m < b) (hk : 3 ≤ k) (hLength : m < k - 1)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ b + m + 1 ∧ (n ≤ m + 1 ∨ b + 1 ≤ n)) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  rintro ⟨a, d, hd, hAP⟩
  by_cases hStep : d ≤ m
  · have hSame (i : ℕ) : i < k → (a + i * d ≤ m + 1 ↔ a ≤ m + 1) := by
      induction i with
      | zero => simp
      | succ i ih =>
        intro hi
        have hPrev := ih (by omega)
        have hNext := (hS _ (hAP _ hi)).2.2
        rw [Nat.succ_mul] at hNext ⊢
        omega
    have hEnd : k - 1 < k := by omega
    have hFirst := hS _ (hAP 0 (by omega))
    simp only [zero_mul, add_zero] at hFirst
    have hLast := hS _ (hAP _ hEnd)
    have hBoth := hSame _ hEnd
    have hLengthStep : k - 1 ≤ (k - 1) * d := by
      have hdOne : 1 ≤ d := hd
      calc
        k - 1 = (k - 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (k - 1) * d := Nat.mul_le_mul_left _ hdOne
    omega
  · have h₀ := hS _ (hAP 0 (by omega))
    have h₁ := hS _ (hAP 1 (by omega))
    have h₂ := hS _ (hAP 2 (by omega))
    simp only [zero_mul, add_zero, one_mul, two_mul] at h₀ h₁ h₂
    omega

/-- At the next span, the cyclic progression can exist even when the
set contains no natural progression of the same length. -/
theorem cyclic_ap_no_nat_ap_at_bound {p k : ℕ} (hp : Odd p) (hp7 : 7 ≤ p)
    (hk : 3 ≤ k) (hShort : 3 * ((p - 1) / 2 + (k - 1) / 2) < 2 * p) :
    let N := (p - 1) / 2 + (k - 1) / 2 + 1
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
      (∃ a d : ZMod p, d ≠ 0 ∧
        ∀ i < k, a + (i : ZMod p) * d ∈ S.image (fun n : ℕ => (n : ZMod p))) ∧
      ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  let b := (p - 1) / 2
  let m := (k - 1) / 2
  let q : ℤ := ((p : ℤ) + 1) / 2
  have hpInt : Odd (p : ℤ) := by
    obtain ⟨u, hu⟩ := hp
    exact ⟨u, by exact_mod_cast hu⟩
  have hb : (b : ℤ) = ((p : ℤ) - 1) / 2 := by dsimp [b]; omega
  have hq : 0 < q ∧ q < (p : ℤ) := by dsimp [q]; omega
  have hGap : 2 * m < b := by
    have hParity := Nat.odd_iff.mp hp
    dsimp [b, m]
    omega
  obtain ⟨x, hx, hBands, hStep, _, _, _, _⟩ :=
    alternating_example (p : ℤ) hpInt (by omega) k hk
  change (∀ i < k, 0 ≤ x i ∧ x i ≤ ((p : ℤ) - 1) / 2 + (m : ℤ)) at hx
  change (∀ i < k, x i ≤ (m : ℤ) ∨ ((p : ℤ) - 1) / 2 ≤ x i) at hBands
  rw [← hb] at hx hBands
  let S := (Finset.range k).image (fun i => (x i).toNat + 1)
  have hS (n : ℕ) (hn : n ∈ S) :
      1 ≤ n ∧ n ≤ b + m + 1 ∧ (n ≤ m + 1 ∨ b + 1 ≤ n) := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    have hi' := Finset.mem_range.mp hi
    have hxi := hx i hi'
    have hbi := hBands i hi'
    have hNat := Int.toNat_of_nonneg hxi.1
    omega
  refine ⟨S, fun n hn => Finset.mem_Icc.mpr ⟨(hS n hn).1, (hS n hn).2.1⟩,
    ?_, no_long_ap_in_separated_intervals hGap hk (by dsimp [m]; omega) hS⟩
  have hqCast : (q : ZMod p) ≠ 0 := by
    intro hz
    have hMod := (ZMod.intCast_eq_intCast_iff' q 0 p).mp (by simpa using hz)
    rw [Int.emod_eq_of_lt hq.1.le hq.2, Int.zero_emod] at hMod
    omega
  have hRes (i : ℕ) : i < k → (x i : ZMod p) = (x 0 : ZMod p) + (i : ZMod p) * (q : ZMod p) := by
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have hNext : (x (i + 1) : ZMod p) = (x i : ZMod p) + (q : ZMod p) := by
        rcases hStep i hi with hPos | hNeg
        · have hEq : x (i + 1) = x i + q := by dsimp [q]; omega
          rw [hEq, Int.cast_add]
        · have hEq : x (i + 1) = x i + q - (p : ℤ) := by dsimp [q]; omega
          rw [hEq, Int.cast_sub, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, sub_zero]
      rw [hNext, ih (by omega), Nat.cast_succ]
      ring
  refine ⟨(x 0 : ZMod p) + 1, (q : ZMod p), hqCast, fun i hi => ?_⟩
  refine Finset.mem_image.mpr ⟨(x i).toNat + 1,
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩, ?_⟩
  rw [Nat.cast_add, Nat.cast_one, ← Int.cast_natCast, Int.toNat_of_nonneg (hx i hi).1, hRes i hi]
  ring

#print axioms cyclic_ap_no_nat_ap_at_bound

end Erdos142ShortArc
