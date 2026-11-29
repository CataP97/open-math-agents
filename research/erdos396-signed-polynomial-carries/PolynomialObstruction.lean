import PolynomialDemand

/-! Zero coefficients preserve the sign of the last nonzero term in a prefix. -/

namespace Erdos396SignedCarry
open Finset

theorem highest_nonzero_sign (c : ℕ→ℤ) {t : ℤ} (ht : 1 ≤ t) {i j : ℕ}
    (ij : i ≤ j) (nonzero : c i≠0)
    (later : ∀ k, i < k → k ≤ j → c k=0)
    (small : ∑ k ∈ range i, |c k| < t) :
    lowTerms c t (j+1)<0 ↔ c i<0 := by
  have sub : range (i+1) ⊆ range (j+1) := Finset.range_subset_range.mpr (Nat.succ_le_succ ij)
  have eq : lowTerms c t (i+1) = lowTerms c t (j+1) := by
    unfold lowTerms
    apply Finset.sum_subset sub
    intro k inBig notSmall
    have hj := Finset.mem_range.mp inBig
    have hi : ¬ k < i+1 := fun h => notSmall (Finset.mem_range.mpr h)
    rw [later k (by omega) (by omega),zero_mul]
  rw [←eq]
  exact leading_coefficient_sign c ht i small nonzero

theorem polynomial_obstructed {p n i s d m w : ℕ} (pr : p.Prime) (sp : 0 < s)
    (iw : i ≤ w) (wn : w < n) (wp : w < p) (mp : 0 < m) (md : m ≤ d)
    (c : ℕ→ℤ) (ci : c 0=(i:ℤ))
    (zero : ∀ j, 0 < j → j < m → c j=0) (nonzero : c m≠0)
    (small : 2*(∑ j ∈ range (d+1), |c j|)<(p:ℤ))
    (repr : (n:ℤ)=lowTerms c ((p:ℤ)^s) (d+1))
    (deficit : ((range d).filter (fun j => lowTerms c ((p:ℤ)^s) (j+1)<0)).card < m) :
    ¬ n.descFactorial (w+1) ∣ n.centralBinom := by
  intro div
  have npos := (Nat.descFactorial_pos.mpr (show w+1 ≤ n by omega)).ne'
  have paid := ((Nat.factorization_le_iff_dvd npos (Nat.centralBinom_pos _).ne').mpr div) p
  exact (Nat.not_le_of_lt deficit)
    ((polynomial_prime_paid pr sp iw wn wp mp md c ci zero nonzero small repr).mp paid)

end Erdos396SignedCarry

#print axioms Erdos396SignedCarry.highest_nonzero_sign
#print axioms Erdos396SignedCarry.polynomial_obstructed
