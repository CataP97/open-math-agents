import CarryBlocks

/-! The two large prime factors of a squared semiprime impose four
specific Kummer inequalities on the opposite cofactors. -/

namespace Erdos396SquareRows

def squareCarryTest (c p q : ℕ) : Prop :=
  p ≤ 2 * ((c * q ^ 2) % p) ∧
  p ^ 2 ≤ 2 * ((c * q ^ 2) % p ^ 2) ∧
  q ≤ 2 * ((c * p ^ 2) % q) ∧
  q ^ 2 ≤ 2 * ((c * p ^ 2) % q ^ 2)

private theorem fewer_than_two_slots {p x : ℕ} (hp : p.Prime) (h : x + x < p ^ 2) :
    x.centralBinom.factorization p < 2 := by
  rw [val_eq_card hp (by decide : (2 : ℕ) ≠ 0) h]
  unfold carrySlots
  have bound := Finset.card_filter_le (s := Finset.Ico (1 : ℕ) 2)
    (fun j => p ^ j ≤ x % p ^ j + x % p ^ j)
  rw [Nat.card_Ico] at bound
  exact bound.trans_lt (by decide)

private theorem three_slot_bounds {c p q : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (small_c : 4 * c ^ 2 < p) (hqmax : q ^ 2 ≤ c * p ^ 2 + c * p ^ 2) :
    c * q ^ 2 + c * q ^ 2 < p ^ 3 ∧ c * p ^ 2 + c * p ^ 2 < q ^ 3 := by
  have central : c * q ^ 2 + c * q ^ 2 < p ^ 3 := by
    calc
      c * q ^ 2 + c * q ^ 2 = (2 * c) * q ^ 2 := by ring
      _ ≤ (2 * c) * (c * p ^ 2 + c * p ^ 2) := Nat.mul_le_mul_left _ hqmax
      _ = (4 * c ^ 2) * p ^ 2 := by ring
      _ < p * p ^ 2 := Nat.mul_lt_mul_of_pos_right small_c (pow_pos hp 2)
      _ = p ^ 3 := by ring
  have hmono := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hpq 2)
  exact ⟨central, (Nat.add_le_add hmono hmono).trans_lt
    (central.trans_le (Nat.pow_le_pow_left hpq 3))⟩

/-- The factor (p*q)^2 of the row at offset i is paid exactly when the
four indicated carry slots of the opposite cofactors are all present. -/
theorem square_row_iff {c p q i : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (offset : i + i < p) (small_c : 4 * c ^ 2 < p) :
    (p * q) ^ 2 ∣ (c * (p * q) ^ 2 + i).centralBinom ↔ squareCarryTest c p q := by
  let n := c * (p * q) ^ 2 + i
  change (p * q) ^ 2 ∣ n.centralBinom ↔ _
  have hne := Nat.centralBinom_ne_zero n
  have pay_p : n.centralBinom.factorization p = (c * q ^ 2).centralBinom.factorization p := by
    rw [show n = p ^ 2 * (c * q ^ 2) + i by dsimp [n]; ring]
    exact drop_low_block hp (by decide) offset
  have pay_q : n.centralBinom.factorization q = (c * p ^ 2).centralBinom.factorization q := by
    rw [show n = q ^ 2 * (c * p ^ 2) + i by dsimp [n]; ring]
    exact drop_low_block hq (by decide) (offset.trans hpq)
  have hsmall {hmax : q ^ 2 ≤ c * p ^ 2 + c * p ^ 2} :
      2 ≤ n.centralBinom.factorization p ∧ 2 ≤ n.centralBinom.factorization q ↔
        squareCarryTest c p q := by
    obtain ⟨p3, q3⟩ := three_slot_bounds hp.pos hpq.le small_c hmax
    rw [pay_p, pay_q, two_carries_iff hp p3, two_carries_iff hq q3]
    simp only [squareCarryTest, two_mul]
    tauto
  constructor
  · intro hdiv
    rw [mul_pow] at hdiv
    have hp2 : 2 ≤ n.centralBinom.factorization p :=
      (hp.pow_dvd_iff_le_factorization hne).mp ((dvd_mul_right _ _).trans hdiv)
    have hq2 : 2 ≤ n.centralBinom.factorization q :=
      (hq.pow_dvd_iff_le_factorization hne).mp ((dvd_mul_left _ _).trans hdiv)
    have hmax : q ^ 2 ≤ c * p ^ 2 + c * p ^ 2 := by
      by_contra! H
      exact (not_lt_of_ge (pay_q ▸ hq2)) (fewer_than_two_slots hq H)
    exact (hsmall (hmax := hmax)).mp ⟨hp2, hq2⟩
  · intro htest
    have hmax : q ^ 2 ≤ c * p ^ 2 + c * p ^ 2 :=
      (htest.2.2.2.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))).trans_eq (by ring)
    obtain ⟨hP, hQ⟩ := (hsmall (hmax := hmax)).mpr htest
    have pd := (hp.pow_dvd_iff_le_factorization hne).mpr hP
    have qd := (hq.pow_dvd_iff_le_factorization hne).mpr hQ
    have hcop := (Nat.coprime_primes hp hq).mpr hpq.ne
    rw [mul_pow]
    exact ((hcop.pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd pd qd

/-- For the square row with coefficient one, the two high slots require
3 p^2 ≤ 2 q^2 and q^2 < 2 p^2 exactly. -/
theorem unscaled_high_slots {p q : ℕ} (h : p ^ 2 < q ^ 2) (hp : 0 < p) :
    (p ^ 2 ≤ 2 * (q ^ 2 % p ^ 2) ∧ q ^ 2 ≤ 2 * (p ^ 2 % q ^ 2)) ↔
      3 * p ^ 2 ≤ 2 * q ^ 2 ∧ q ^ 2 < 2 * p ^ 2 := by
  rw [Nat.mod_eq_of_lt h]
  have remainder (upper : q ^ 2 < 2 * p ^ 2) : q ^ 2 % p ^ 2 = q ^ 2 - p ^ 2 := by
    rw [Nat.mod_eq_sub_mod h.le, Nat.mod_eq_of_lt (by omega)]
  constructor
  · rintro ⟨h1, h2⟩
    have upper : q ^ 2 < 2 * p ^ 2 := by
      by_contra! bad
      have eq : q ^ 2 = 2 * p ^ 2 := by omega
      rw [eq, Nat.mul_mod_left, Nat.mul_zero] at h1
      exact (not_le_of_gt (pow_pos hp 2)) h1
    rw [remainder upper] at h1
    exact ⟨by omega, upper⟩
  · rintro ⟨low, upper⟩
    rw [remainder upper]
    exact ⟨by omega, by omega⟩

#print axioms square_row_iff
#print axioms unscaled_high_slots

end Erdos396SquareRows
