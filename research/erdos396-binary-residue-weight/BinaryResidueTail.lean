import BinaryResidueWeight

/-! All sufficiently high binary weights occur in every odd residue class. -/

namespace Erdos396BinaryResidueWeight

theorem odd_has_period {modulus : ℕ} (hOdd : Odd modulus) :
    ∃ period > 0, 2 ^ period ≡ 1 [MOD modulus] := by
  exact ⟨modulus.totient, Nat.totient_pos.mpr (Odd.pos hOdd),
    Nat.ModEq.pow_totient hOdd.coprime_two_left⟩

private theorem split_power {modulus period exponent : ℕ}
    (hPos : 0 < period) (hPeriod : 2 ^ period ≡ 1 [MOD modulus])
    (hSmall : exponent < period) :
    ∃ e < period, 2 ^ e + 2 ^ e ≡ 2 ^ exponent [MOD modulus] := by
  cases exponent with
  | zero =>
    refine ⟨period - 1, by omega, ?_⟩
    rw [← Nat.mul_two, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ period)]
    simpa using hPeriod
  | succ e =>
    refine ⟨e, by omega, ?_⟩
    rw [← Nat.mul_two, ← pow_succ]

private theorem extend_one {modulus period residue : ℕ}
    (hPos : 0 < period) (hPeriod : 2 ^ period ≡ 1 [MOD modulus])
    (exponents : List ℕ) (hNonempty : exponents ≠ [])
    (hSmall : ∀ e ∈ exponents, e < period)
    (hResidue : powersSum exponents ≡ residue [MOD modulus]) :
    ∃ es : List ℕ, es.length = exponents.length + 1 ∧ (∀ e ∈ es, e < period) ∧
      powersSum es ≡ residue [MOD modulus] := by
  cases exponents with
  | nil => exact False.elim (hNonempty rfl)
  | cons e rest =>
    obtain ⟨j, hj, hSplit⟩ := split_power hPos hPeriod (hSmall e (by simp))
    refine ⟨j :: j :: rest, by simp, ?_, ?_⟩
    · intro k hk
      simp only [List.mem_cons] at hk
      rcases hk with rfl | rfl | hk
      · exact hj
      · exact hj
      · exact hSmall k (List.mem_cons_of_mem _ hk)
    · change 2 ^ j + (2 ^ j + powersSum rest) ≡ residue [MOD modulus]
      rw [← Nat.add_assoc]
      exact (hSplit.add (Nat.ModEq.refl _)).trans hResidue

/-- A nonempty walk to a residue can be increased to any larger length. -/
theorem extend_to_weight {modulus period residue : ℕ}
    (hPos : 0 < period) (hPeriod : 2 ^ period ≡ 1 [MOD modulus])
    (exponents : List ℕ) (hNonempty : exponents ≠ [])
    (hSmall : ∀ e ∈ exponents, e < period)
    (hResidue : powersSum exponents ≡ residue [MOD modulus]) (extra : ℕ) :
    ∃ es : List ℕ, es.length = exponents.length + extra ∧ (∀ e ∈ es, e < period) ∧
      powersSum es ≡ residue [MOD modulus] := by
  induction extra with
  | zero => exact ⟨exponents, by simp, hSmall, hResidue⟩
  | succ extra ih =>
    obtain ⟨es, hLength, hEs, hMod⟩ := ih
    have hNE : es ≠ [] := by
      intro h
      have hx : 0 < exponents.length := List.length_pos_of_ne_nil hNonempty
      simp only [h, List.length_nil] at hLength
      omega
    obtain ⟨longer, hLong, hLongSmall, hLongMod⟩ := extend_one hPos hPeriod es hNE hEs hMod
    exact ⟨longer, by rw [hLong, hLength, Nat.add_assoc], hLongSmall, hLongMod⟩

/-- A nonempty walk lifts to arbitrarily large integers of its exact weight. -/
theorem lift_arbitrarily_large {modulus period residue : ℕ}
    (hPos : 0 < period) (hPeriod : 2 ^ period ≡ 1 [MOD modulus])
    (exponents : List ℕ) (hNonempty : exponents ≠ [])
    (hSmall : ∀ e ∈ exponents, e < period)
    (hResidue : powersSum exponents ≡ residue [MOD modulus]) (lower : ℕ) :
    ∃ n ≥ lower, n ≡ residue [MOD modulus] ∧ weight n = exponents.length := by
  obtain ⟨n, _, hMod, hWeight⟩ :=
    lifts_to_binary hPeriod exponents rfl hSmall hResidue
  have hn : 0 < n := by
    by_contra! h
    have hx : 0 < exponents.length := List.length_pos_of_ne_nil hNonempty
    simp [Nat.eq_zero_of_le_zero h, weight] at hWeight
    omega
  have hPow : lower ≤ 2 ^ (period * lower) :=
    (Nat.le_of_lt (show lower < 2 ^ lower from Nat.lt_two_pow_self)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hPos))
  refine ⟨2 ^ (period * lower) * n, hPow.trans (Nat.le_mul_of_pos_right _ hn), ?_, ?_⟩
  · rw [pow_mul]
    simpa using (hPeriod.pow lower).mul hMod
  · have hShift : weight (2 ^ (period * lower) * n) = weight n := by
      simpa [weight] using (weight_block (high := n)
        (show 0 < 2 ^ (period * lower) by positivity))
    exact hShift.trans hWeight

/-- Every odd residue class has arbitrarily large representatives at any
positive weight at least that of one known positive representative. -/
theorem every_higher_weight_in_odd_class {modulus seed count : ℕ}
    (hOdd : Odd modulus) (hSeed : 0 < weight seed) (hCount : weight seed ≤ count)
    (lower : ℕ) :
    ∃ n ≥ lower, n ≡ seed [MOD modulus] ∧ weight n = count := by
  obtain ⟨period, hPos, hPeriod⟩ := odd_has_period hOdd
  obtain ⟨exponents, hLen, hSmall, hResidue⟩ := decompose_binary_weight hPos hPeriod seed
  have hNonempty : exponents ≠ [] := by
    intro h
    simp only [h, List.length_nil] at hLen
    omega
  obtain ⟨es, hLength, hEs, hMod⟩ :=
    extend_to_weight hPos hPeriod exponents hNonempty hSmall hResidue (count - weight seed)
  have hExact : es.length = count := by omega
  obtain ⟨n, hn, hnr, hw⟩ := lift_arbitrarily_large hPos hPeriod es
    (by intro h; simp only [h, List.length_nil] at hExact; omega) hEs hMod lower
  exact ⟨n, hn, hnr, hw.trans hExact⟩

#print axioms odd_has_period
#print axioms extend_to_weight
#print axioms lift_arbitrarily_large
#print axioms every_higher_weight_in_odd_class

end Erdos396BinaryResidueWeight
