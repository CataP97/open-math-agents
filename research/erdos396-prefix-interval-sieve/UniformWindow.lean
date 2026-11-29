import PowerDeficit
import LegendreObstruction

/-! Add the per-power bounds to exclude whole intervals or binary submasks. -/

namespace Erdos396PrefixInterval

open Finset Erdos396FirstShell

def sumDeficit (p w n fuel : ℕ) : ℤ :=
  ∑ j∈Ico 1 fuel, scaleDeficit (p^j) w n

def intervalDeficit (p w lo hi fuel : ℕ) : ℤ :=
  ∑ j∈Ico 1 fuel, scaleContribution (p^j) w (intervalResidueMax (p^j) lo hi)

private theorem bounded_legendre {p n fuel : ℕ} (prime : p.Prime)
    (positive : 0<fuel) (small : n<p^fuel) :
    legendre p n = ∑ i∈Ico 1 fuel, n/p^i := by
  have logSmall : Nat.log p n < fuel := by
    by_cases zero : n=0
    · simpa [zero] using positive
    · exact (Nat.log_lt_iff_lt_pow prime.one_lt zero).mpr small
  rw [legendre_eq_factorization p n prime, Nat.factorization_factorial prime logSmall]

theorem finite_deficit_eq {p w n fuel : ℕ} (prime : p.Prime)
    (positive : 0<fuel) (covered : 2*n<p^fuel) :
    sumDeficit p w n fuel = 3*(legendre p n : ℤ) -
      (legendre p (2*n) : ℤ) - (legendre p (n-w) : ℤ) := by
  rw [bounded_legendre prime positive (show n<p^fuel by omega),
    bounded_legendre prime positive covered,
    bounded_legendre prime positive (show n-w<p^fuel by omega)]
  simp only [sumDeficit,scaleDeficit,Finset.sum_sub_distrib,Finset.mul_sum,Nat.cast_sum]

theorem positive_deficit_excluded {p w n fuel : ℕ} (prime : p.Prime) (fit : w≤n)
    (positive : 0<fuel) (covered : 2*n<p^fuel) (deficit : 0<sumDeficit p w n fuel) :
    ¬ n.descFactorial w ∣ n.centralBinom := by
  rw [finite_deficit_eq prime positive covered] at deficit
  exact legendre_failure prime fit (by omega)

theorem interval_deficit_lower {p w lo hi n fuel : ℕ} (base : 0<p)
    (fit : w≤lo) (left : lo≤n) (right : n≤hi) :
    intervalDeficit p w lo hi fuel ≤ sumDeficit p w n fuel :=
  Finset.sum_le_sum (fun j _ => scale_deficit_interval_lower (pow_pos base j) fit left right)

theorem uniform_window_obstruction {p w lo hi fuel : ℕ} (prime : p.Prime)
    (fit : w≤lo) (positive : 0<fuel) (covered : 2*hi<p^fuel)
    (deficit : 0 < intervalDeficit p w lo hi fuel) :
    ∀ n, lo≤n → n≤hi → ¬ n.descFactorial w ∣ n.centralBinom := by
  intro n left right
  exact positive_deficit_excluded prime (fit.trans left) positive (by omega)
    (deficit.trans_le (interval_deficit_lower prime.pos fit left right))

theorem submask_mod_le {m n : ℕ} (subset : m &&& n=m) (i : ℕ) :
    m%2^i ≤ n%2^i := by
  calc
    _ = (m &&& n)%2^i := congrArg (fun a : ℕ => a%2^i) subset.symm
    _ = (m%2^i) &&& (n%2^i) := Nat.and_mod_two_pow
    _ ≤ _ := Nat.and_le_right

private theorem submask_le {m n : ℕ} (subset : m &&& n=m) : m≤n :=
  subset.symm.le.trans Nat.and_le_right

theorem binary_submask_deficit_ge {m n w fuel : ℕ} (subset : m &&& n = m) (fit : w ≤ m) :
    sumDeficit 2 w n fuel ≤ sumDeficit 2 w m fuel := by
  apply Finset.sum_le_sum
  intro j _
  have hp : 0 < (2:ℕ)^j := by positivity
  rw [scale_deficit_eq hp (fit.trans (submask_le subset)),scale_deficit_eq hp fit]
  exact scale_contribution_antitone _ _ (submask_mod_le subset j)

theorem binary_deficit_eq_weight {n w fuel : ℕ} (fit : w≤n)
    (positive : 0<fuel) (covered : 2*n<2^fuel) :
    sumDeficit 2 w n fuel = (w:ℤ)+weight (n-w)-2*(weight n : ℤ) := by
  rw [finite_deficit_eq Nat.prime_two positive covered,
    legendre_eq_factorization 2 n Nat.prime_two,
    legendre_eq_factorization 2 (2*n) Nat.prime_two,
    legendre_eq_factorization 2 (n-w) Nat.prime_two,
    Nat.factorization_factorial_mul Nat.prime_two,
    ← demand_eq_valuation n, ← demand_eq_valuation (n-w)]
  have hi : weight n ≤ n := Nat.digit_sum_le 2 n
  have low : weight (n-w) ≤ n-w := Nat.digit_sum_le 2 (n-w)
  unfold demand
  omega

theorem binary_obstruction_for_all_submasks {n w fuel : ℕ}
    (positive : 0<fuel) (covered : 2*n<2^fuel)
    (baseDeficit : 2*weight n < w+weight (n-w)) :
    ∀ m, m &&& n = m → w ≤ m → ¬ m.descFactorial w ∣ m.centralBinom := by
  intro m sub fit
  have smaller := submask_le sub
  have root : 0 < sumDeficit 2 w n fuel := by
    rw [binary_deficit_eq_weight (fit.trans smaller) positive covered]
    omega
  exact positive_deficit_excluded Nat.prime_two fit positive (by omega)
    (root.trans_le (binary_submask_deficit_ge sub fit))

end Erdos396PrefixInterval

#print axioms Erdos396PrefixInterval.finite_deficit_eq
#print axioms Erdos396PrefixInterval.uniform_window_obstruction
#print axioms Erdos396PrefixInterval.submask_mod_le
#print axioms Erdos396PrefixInterval.binary_submask_deficit_ge
#print axioms Erdos396PrefixInterval.binary_deficit_eq_weight
#print axioms Erdos396PrefixInterval.binary_obstruction_for_all_submasks
