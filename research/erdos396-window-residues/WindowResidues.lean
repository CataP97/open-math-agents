import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace Erdos396WindowResidues

private theorem factorization_centralBinom_eq_card
    {p n b : ℕ} (hp : p.Prime) (hb : b ≠ 0) (hbound : n + n < p ^ b) :
    n.centralBinom.factorization p =
      ((Finset.Ico 1 b).filter (fun j => p ^ j ≤ n % p ^ j + n % p ^ j)).card := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  exact Nat.factorization_choose' hp (Nat.log_lt_of_lt_pow' hb hbound)

/-- Through digit `t`, the carries of the endpoint are determined by the offset.
This bound also appears in Left to Solve note #192494. -/
theorem factorization_centralBinom_le_offset_add
    {p n i t b : ℕ} (hp : p.Prime) (hi : i ≤ n) (hb : b ≠ 0)
    (hbound : n + n < p ^ b) (hpow : p ^ t ∣ n - i) :
    n.centralBinom.factorization p ≤ i.centralBinom.factorization p + (b - (t + 1)) := by
  classical
  let carries (x : ℕ) :=
    (Finset.Ico 1 b).filter (fun j => p ^ j ≤ x % p ^ j + x % p ^ j)
  have hsubset : carries n ⊆ carries i ∪ Finset.Ico (t + 1) b := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjRange, hjCarry⟩
    by_cases hjt : j ≤ t
    · have hjDvd : p ^ j ∣ n - i := (pow_dvd_pow p hjt).trans hpow
      have hjEq : i % p ^ j = n % p ^ j := (Nat.modEq_iff_dvd' hi).2 hjDvd
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjRange, by simpa [hjEq] using hjCarry⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, (Finset.mem_Ico.mp hjRange).2⟩)
  have hiBound : i + i < p ^ b := by omega
  calc
    n.centralBinom.factorization p = (carries n).card :=
      factorization_centralBinom_eq_card hp hb hbound
    _ ≤ (carries i ∪ Finset.Ico (t + 1) b).card := Finset.card_le_card hsubset
    _ ≤ (carries i).card + (Finset.Ico (t + 1) b).card := Finset.card_union_le _ _
    _ = i.centralBinom.factorization p + (b - (t + 1)) := by
      rw [factorization_centralBinom_eq_card hp hb hiBound, Nat.card_Ico]

private theorem interval_div_eq {n m q : ℕ} (hm : m ≤ n) (hq : 0 < q) :
    n / q = (n - m) / q + (m / q + if n % q < m % q then 1 else 0) := by
  have hsum : n - m + m = n := Nat.sub_add_cancel hm
  have hdiv := @Nat.add_div (n - m) m q hq
  rw [hsum] at hdiv
  have hmod : n % q = ((n - m) % q + m % q) % q := by
    rw [← Nat.add_mod, hsum]
  have hleft := Nat.mod_lt (n - m) hq
  have hright := Nat.mod_lt m hq
  split at hdiv
  next hcarry =>
    have hlow : n % q < m % q := by
      rw [hmod, Nat.mod_eq_sub_mod hcarry, Nat.mod_eq_of_lt (by omega)]
      omega
    simpa [hlow, Nat.add_assoc] using hdiv
  next hcarry =>
    have hhigh : ¬ n % q < m % q := by
      rw [hmod, Nat.mod_eq_of_lt (by omega)]
      omega
    simpa [hhigh] using hdiv

/-- Exact demand at a prime, expressed as counts of multiples of each prime power. -/
theorem window_factorization_eq_sum
    {p n m b : ℕ} (hp : p.Prime) (hm : m ≤ n) (hb : b ≠ 0) (hbound : n < p ^ b) :
    (n.descFactorial m).factorization p =
      ∑ j ∈ Finset.Ico 1 b, (m / p ^ j + if n % p ^ j < m % p ^ j then 1 else 0) := by
  have h := congrArg (fun x : ℕ => x.factorization p) (Nat.factorial_mul_descFactorial hm)
  simp only [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.descFactorial_pos.mpr hm).ne',
    Finsupp.coe_add, Pi.add_apply] at h
  rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow' hb (show n - m < p ^ b by omega)),
    Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow' hb hbound)] at h
  conv at h => rhs; arg 2; ext j; rw [interval_div_eq hm (pow_pos hp.pos j)]
  rw [Finset.sum_add_distrib] at h
  exact Nat.add_left_cancel h

/-- A full residue class can be rejected from the low digits alone whenever its exact low
demand exceeds its low carry count plus the number of available high carry indices. -/
theorem window_residue_necessary
    {p n m t b : ℕ} (hp : p.Prime) (hm : m ≤ n) (ht : t < b)
    (hbound : n + n < p ^ b) (hwitness : n.descFactorial m ∣ n.centralBinom) :
    (∑ j ∈ Finset.Ico 1 (t + 1),
      (m / p ^ j + if (n % p ^ t) % p ^ j < m % p ^ j then 1 else 0)) ≤
      (n % p ^ t).centralBinom.factorization p + (b - (t + 1)) := by
  let r := n % p ^ t
  have hmod : p ^ t ∣ n - r :=
    (Nat.modEq_iff_dvd' (Nat.mod_le n _)).1 (by
      change (n % p ^ t) % p ^ t = n % p ^ t
      exact Nat.mod_mod _ _)
  have hb : b ≠ 0 := by omega
  have hcarry := factorization_centralBinom_le_offset_add hp (Nat.mod_le n _) hb hbound hmod
  have hdemand := (Nat.factorization_le_iff_dvd (Nat.descFactorial_pos.mpr hm).ne'
    (Nat.centralBinom_ne_zero n)).2 hwitness p
  rw [window_factorization_eq_sum hp hm hb (by omega)] at hdemand
  have hlow :
      (∑ j ∈ Finset.Ico 1 (t + 1),
        (m / p ^ j + if r % p ^ j < m % p ^ j then 1 else 0)) ≤
      ∑ j ∈ Finset.Ico 1 b, (m / p ^ j + if n % p ^ j < m % p ^ j then 1 else 0) := by
    calc
      _ = ∑ j ∈ Finset.Ico 1 (t + 1),
          (m / p ^ j + if n % p ^ j < m % p ^ j then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjt : j ≤ t := by have := (Finset.mem_Ico.mp hj).2; omega
        rw [show r % p ^ j = n % p ^ j from Nat.mod_mod_of_dvd _ (pow_dvd_pow p hjt)]
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, by have := (Finset.mem_Ico.mp hj).2; omega⟩
        · intros
          exact Nat.zero_le _
  exact hlow.trans (hdemand.trans hcarry)

theorem no_k17_witness_mod_two_pow_48_eq_33 {n : ℕ} (hupper : n ≤ 10 ^ 17)
    (hresidue : n % 2 ^ 48 = 33) : ¬ n.descFactorial 18 ∣ n.centralBinom := by
  intro hwitness
  have hsmall : n % 2 ^ 48 ≤ n := Nat.mod_le _ _
  have hlower : 18 ≤ n := by omega
  have hbound : n + n < 2 ^ 58 := by norm_num at hupper ⊢; omega
  have h := window_residue_necessary (t := 48) Nat.prime_two hlower (by decide) hbound hwitness
  have hcarry : (Nat.centralBinom 33).factorization 2 = 2 := by
    rw [factorization_centralBinom_eq_card (b := 8) Nat.prime_two (by decide) (by decide)]
    decide +kernel
  have hdemand :
      (∑ j ∈ Finset.Ico 1 (48 + 1),
        (18 / 2 ^ j + if 33 % 2 ^ j < 18 % 2 ^ j then 1 else 0)) = 20 := by
    decide +kernel
  rw [hresidue, hcarry, hdemand] at h
  omega

#print axioms no_k17_witness_mod_two_pow_48_eq_33
#print axioms window_factorization_eq_sum
#print axioms window_residue_necessary

#print axioms factorization_centralBinom_le_offset_add

end Erdos396WindowResidues
