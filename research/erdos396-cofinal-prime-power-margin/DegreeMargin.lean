import CyclotomicPowers

/-! Cyclotomic degree bounds give a uniform margin for every prime power in a row. -/

namespace Erdos396CyclotomicPowers

open Finset Polynomial

private def coefficientMass (f : ℤ[X]) : ℕ :=
  ∑ j∈range (f.natDegree+1), (f.coeff j).natAbs

private theorem eval_le_mass_mul_pow (f : ℤ[X]) {x : ℕ} (hx : 1≤x) :
    (f.eval (x : ℤ)).natAbs ≤ coefficientMass f * x^f.natDegree := by
  rw [eval_eq_sum_range]
  calc
    _ ≤ ∑ j∈range (f.natDegree+1), ((f.coeff j) * (x : ℤ)^j).natAbs :=
      Int.natAbs_sum_le _ _
    _ ≤ ∑ j∈range (f.natDegree+1), (f.coeff j).natAbs * x^f.natDegree := by
      apply sum_le_sum
      intro j hj
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (Nat.le_of_lt_succ (mem_range.mp hj)))
    _ = _ := by rw [coefficientMass, sum_mul]

theorem eventual_cyclotomic_margin {e r : ℕ} (he : 0<e) (hroom : r*e.totient<e) :
    ∃ M : ℕ, ∀ x≥M, 1<x ∧
      ∀ d∈e.divisors, (cyclotomicValue x d)^r ≤ x^e-1 := by
  let mass (d : ℕ) := coefficientMass (cyclotomic d ℤ)
  let C := ∑ d∈e.divisors, (mass d)^r
  refine ⟨C+2, fun x hx => ⟨by omega, ?_⟩⟩
  intro d hd
  have hX : 1<x := by omega
  have hde : d.totient ≤ e.totient :=
    Nat.le_of_dvd (Nat.totient_pos.mpr he) (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
  have hexp : r*d.totient+1 ≤ e :=
    Nat.succ_le_of_lt ((Nat.mul_le_mul_left r hde).trans_lt hroom)
  have hMass : mass d ^ r < x :=
    (show mass d ^ r ≤ C from single_le_sum (fun a _ => Nat.zero_le ((mass a)^r)) hd).trans_lt
      (by omega)
  apply Nat.le_sub_one_of_lt
  calc
    (cyclotomicValue x d)^r ≤ ((mass d) * x^d.totient)^r := by
      apply Nat.pow_le_pow_left _ r
      simpa only [cyclotomicValue, mass, natDegree_cyclotomic] using
        (eval_le_mass_mul_pow (cyclotomic d ℤ) hX.le)
    _ = mass d ^ r * x^(r*d.totient) := by rw [mul_pow, ← pow_mul, Nat.mul_comm r]
    _ < x * x^(r*d.totient) := Nat.mul_lt_mul_of_pos_right hMass (pow_pos (by omega) _)
    _ ≤ x^e := by rw [← pow_succ']; exact Nat.pow_le_pow_right hX.le hexp

theorem eventual_prime_power_margin {e r : ℕ} (he : 0<e) (hroom : r*e.totient<e) :
    ∃ M : ℕ, ∀ x≥M, ∀ p : ℕ, p.Prime → ¬p∣e → p∣x^e-1 →
      (p^((x^e-1).factorization p))^r ≤ x^e-1 := by
  obtain ⟨M, hM⟩ := eventual_cyclotomic_margin he hroom
  exact ⟨M, fun x hx p hp hn hd =>
    cyclotomic_prime_power_margin (hM x hx).1 he hp hn hd (hM x hx).2⟩

#print axioms eventual_cyclotomic_margin
#print axioms eventual_prime_power_margin

end Erdos396CyclotomicPowers
