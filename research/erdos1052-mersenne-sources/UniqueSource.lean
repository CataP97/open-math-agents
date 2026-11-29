import ExponentReduction
import SourceBudgets

/-! The valuation of a simple Mersenne factor identifies its unique source. -/

namespace Erdos1052MersenneSources

open Finset

/-- In the thick branch with a binary exponent divisible by four, every
simple Mersenne divisor has exactly one odd unitary source. The reduced
source already supplies one copy, and the source exponent is coprime to
the target. -/
theorem unique_mersenne_source {n p k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hk : p+1=2^k) (hSimple : n.factorization p = 1)
    (ha : 4 ∣ padicValNat 2 n) :
    ∃ q ∈ n.primeFactors.erase 2,
      (q^n.factorization q+1).factorization p = 1 ∧
      Odd (n.factorization q) ∧
      (q^((n.factorization q).gcd (2^(k-1)-1))+1).factorization p = 1 ∧
      ¬p ∣ n.factorization q ∧
      ∀ r ∈ n.primeFactors, p ∣ r^n.factorization r+1 ↔ r = q := by
  let f (q : ℕ) := (q^n.factorization q+1).factorization p
  have hp2 := (mersenne_parameters hp hk).2.1
  have hPE : (2:ℕ).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h =>
      (Nat.not_le_of_gt hp2) (Nat.le_of_dvd (by decide : 0 < (2:ℕ)) h))
  have hSum : ∑ q ∈ n.primeFactors, f q = 1 := calc
    _ = (2:ℕ).factorization p+n.factorization p := by
      simpa only [f, Nat.add_comm 1] using
        Erdos1052SinkBudgets.successor_valuation_balance hn p
    _ = _ := by rw [hPE, hSimple, zero_add]
  have hFind : ∃ q ∈ n.primeFactors, 0 < f q := by
    by_contra! hNone
    have hZ : ∑ q ∈ n.primeFactors, f q = 0 := sum_eq_zero fun q hq =>
      Nat.eq_zero_of_le_zero (hNone q hq)
    omega
  obtain ⟨q, hq, hVal⟩ := hFind
  have hSplit : (∑ r ∈ n.primeFactors.erase q, f r)+f q = 1 :=
    (sum_erase_add _ _ hq).trans hSum
  have hOne : f q = 1 := by omega
  have hRest : ∑ r ∈ n.primeFactors.erase q, f r = 0 := by omega
  have hqd : p ∣ q^n.factorization q+1 := by
    rw [← pow_one p, hp.pow_dvd_iff_le_factorization (by omega)]
    exact hOne.ge
  have hNotTwo : q ≠ 2 := by
    rintro rfl
    apply mersenne_not_binary_source hp hk ha
    simpa only [Nat.factorization_def _ Nat.prime_two] using hqd
  have hqe : 0 < n.factorization q := by
    obtain ⟨hqp, hqd, hnn⟩ := Nat.mem_primeFactors.mp hq
    exact hqp.factorization_pos_of_dvd hnn hqd
  obtain ⟨hReduced, hNoExp⟩ := single_copy_reduced_source hp hk hqe hqd hOne
  refine ⟨q, mem_erase.mpr ⟨hNotTwo, hq⟩, hOne,
    ((mersenne_source_iff hp hk hqe).mp hqd).1, hReduced, hNoExp, ?_⟩
  intro r hr
  constructor
  · intro hrD
    by_contra hne
    have hRi := mem_erase.mpr ⟨hne, hr⟩
    have hLe : f r ≤ ∑ x ∈ n.primeFactors.erase q, f x :=
      single_le_sum (fun _ _ => Nat.zero_le _) hRi
    have hPos : 0 < f r := hp.factorization_pos_of_dvd (by omega) hrD
    omega
  · rintro rfl
    exact hqd

#print axioms unique_mersenne_source

end Erdos1052MersenneSources
