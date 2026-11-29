import CapExample

/-! Apply the supplier tests to the product identity for a unitary perfect number. -/

namespace Erdos1052DonorAssignment

open Finset

theorem exponent_box_supplies_demands {n : ℕ} {low high : ℕ → ℕ} (nz : n ≠ 0)
    (balance : (∏ q ∈ n.primeFactors, (1 + q^n.factorization q)) = 2*n)
    (floor : ∀ p ∈ n.primeFactors.erase 2, low p ≤ n.factorization p)
    (cap : ∀ q ∈ n.primeFactors, n.factorization q ≤ high q) :
    ∃ e : ℕ → ℕ, (∀ q ∈ n.primeFactors, 0 < e q ∧ e q ≤ high q) ∧
      ∀ p ∈ n.primeFactors.erase 2, p^(low p) ∣ ∏ q ∈ n.primeFactors, (1 + q^(e q)) := by
  refine ⟨n.factorization, ?_, ?_⟩
  · intro q hq
    have h := Nat.mem_primeFactors.mp hq
    exact ⟨h.1.factorization_pos_of_dvd nz h.2.1, cap q hq⟩
  · intro p hp
    rw [balance]
    exact (pow_dvd_pow p (floor p hp)).trans ((Nat.ordProj_dvd n p).trans (dvd_mul_left n 2))

theorem bound_five_in_small_box {n : ℕ} (nz : n ≠ 0)
    (support : n.primeFactors = {2, 3, 5})
    (balance : (∏ q ∈ n.primeFactors, (1 + q^n.factorization q)) = 2*n)
    (cap_two : n.factorization 2 ≤ 9) (cap_three : n.factorization 3 ≤ 9) :
    n.factorization 5 ≤ 3 := by
  by_contra! large
  let a := n.factorization 2
  let b := n.factorization 3
  let c := n.factorization 5
  let U := (1+2^a)*(1+3^b)
  let V := 1+5^c
  have pos {p : ℕ} (h : p ∈ ({2,3,5} : Finset ℕ)) : 0 < n.factorization p := by
    have member : p ∈ n.primeFactors := support.symm ▸ h
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp member
    exact hp.factorization_pos_of_dvd nz hd
  have hv : ¬5 ∣ V := by
    have d : 5 ∣ 5^c := dvd_pow_self 5 (pos (by simp)).ne'
    intro h
    exact (by decide : ¬ 5 ∣ 1) (by simpa [V] using Nat.dvd_sub h d)
  have multiple : 5^4 ∣ U*V := by
    have full : (∏ q ∈ n.primeFactors, (1 + q^n.factorization q)) = U*V := by
      rw [support]
      norm_num [U,V,a,b,c,Finset.prod_insert,mul_assoc]
    rw [← full, balance]
    exact (pow_dvd_pow 5 (show 4 ≤ c from large)).trans
      ((Nat.ordProj_dvd n 5).trans (dvd_mul_left n 2))
  have term_ne_zero (q e : ℕ) : 1 + q^e ≠ 0 := by omega
  have hU : U ≠ 0 := mul_ne_zero (term_ne_zero 2 a) (term_ne_zero 3 b)
  have hV : V ≠ 0 := term_ne_zero 5 c
  have five : Nat.Prime 5 := by decide
  have val := (five.pow_dvd_iff_le_factorization (mul_ne_zero hU hV)).mp multiple
  rw [Nat.factorization_mul hU hV, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hv, add_zero] at val
  have impossible := (two_suppliers_minimum_cap 9).mp
    ⟨a,b,pos (by simp),cap_two,pos (by simp),cap_three,
      (five.pow_dvd_iff_le_factorization hU).mpr val⟩
  omega

end Erdos1052DonorAssignment

#print axioms Erdos1052DonorAssignment.exponent_box_supplies_demands
#print axioms Erdos1052DonorAssignment.bound_five_in_small_box
