import Saturation

/-! Exact tests for primes in the highest ranges of a saturated cofactor row. -/

namespace Erdos396Saturation

theorem carries_le_log (p c : ℕ) : carries p c ≤ Nat.log p (2 * c) := by
  unfold carries
  refine (Finset.card_filter_le _ _).trans ?_
  simp [Nat.card_Icc]

/-- A large prime occurring to exponent `e` needs at least `p^e / 2` in its cofactor. -/
theorem tail_power_bound {p row : ℕ} (hr : 0 < row)
    (h : row.factorization p ≤ carries p (row / p ^ row.factorization p)) :
    p ^ (2 * row.factorization p) ≤ 2 * row := by
  let e := row.factorization p
  let c := row / p ^ e
  have hm : p ^ e * c = row := Nat.mul_div_cancel' (Nat.ordProj_dvd row p)
  have hc : c ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hm
    omega
  have he : e ≤ Nat.log p (2 * c) := h.trans (carries_le_log p c)
  have hc' : 2 * c ≠ 0 := by omega
  have hb : p ^ e ≤ 2 * c := Nat.pow_le_of_le_log hc' he
  calc
    p ^ (2 * e) = p ^ e * p ^ e := by rw [two_mul, pow_add]
    _ ≤ p ^ e * (2 * c) := Nat.mul_le_mul_left _ hb
    _ = 2 * row := by rw [← hm]; ring

/-- Below the second base-`p` power, a carry can only occur at slot one. -/
theorem one_carry_below_square {p c : ℕ} (hp : p.Prime) (hc : 2 * c < p ^ 2) :
    1 ≤ carries p c ↔ p ≤ 2 * (c % p) := by
  have hlog : Nat.log p (2 * c) < 2 :=
    Nat.log_lt_of_lt_pow' (by decide) hc
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Finset.card_pos.mp h
    obtain ⟨hmem, hcarry⟩ := Finset.mem_filter.mp hj
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hmem
    have heq : j = 1 := by omega
    simpa [heq] using hcarry
  · intro h
    have hle : p ^ 1 ≤ 2 * c := by
      simpa only [pow_one] using h.trans (Nat.mul_le_mul_left 2 (Nat.mod_le c p))
    exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_log_of_pow_le hp.one_lt hle⟩, by simpa using h⟩⟩

/-- Above the cube-root cutoff, the entire tail predicate has one explicit digit test. -/
theorem tail_above_cube_root_iff {p row : ℕ} (hp : p.Prime) (hr : 0 < row) (hd : p ∣ row)
    (hlarge : 2 * row < p ^ 3) :
    row.factorization p ≤ carries p (row / p ^ row.factorization p) ↔
      row.factorization p = 1 ∧ p ≤ 2 * ((row / p) % p) := by
  have hepos := hp.factorization_pos_of_dvd hr.ne' hd
  have hm := Nat.mul_div_cancel' hd
  have hcsq : 2 * (row / p) < p ^ 2 := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left p h
    have hid : p * (2 * (row / p)) = 2 * row := by
      calc
        _ = 2 * (p * (row / p)) := by ring
        _ = 2 * row := congrArg (2 * ·) hm
    have hpow : p * p ^ 2 = p ^ 3 := by ring
    rw [hid, hpow] at hmul
    omega
  constructor
  · intro h
    have hpow := tail_power_bound hr h
    have he : row.factorization p = 1 := by
      by_contra hne
      have hle : p ^ 3 ≤ p ^ (2 * row.factorization p) :=
        Nat.pow_le_pow_right hp.pos (by omega)
      omega
    refine ⟨he, (one_carry_below_square hp hcsq).mp ?_⟩
    simpa only [he, pow_one] using h
  · rintro ⟨he, h⟩
    simpa only [he, pow_one] using (one_carry_below_square hp hcsq).mpr h

#print axioms carries_le_log
#print axioms tail_power_bound
#print axioms one_carry_below_square
#print axioms tail_above_cube_root_iff

end Erdos396Saturation
