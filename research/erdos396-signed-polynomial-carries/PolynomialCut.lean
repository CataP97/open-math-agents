import SignedCarry

/-! A signed polynomial block determines the carry at each internal cut. -/

namespace Erdos396SignedCarry
open Finset

def lowTerms (c : ℕ→ℤ) (t : ℤ) (j : ℕ) : ℤ := ∑ i ∈ range j,c i*t^i

theorem abs_lowTerms_le (c : ℕ→ℤ) {t : ℤ} (ht : 1 ≤ t) {j m : ℕ} (jm : j ≤ m) :
    |lowTerms c t j| ≤ (∑ i ∈ range m,|c i|)*t^(j-1) := by
  have tn : 0 ≤ t := by omega
  calc
    _ ≤ ∑ i ∈ range j,|c i*t^i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ range j,|c i| * t^i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [abs_mul,abs_of_nonneg (pow_nonneg tn _)]
    _ ≤ ∑ i ∈ range j,|c i| * t^(j-1) := by
      apply Finset.sum_le_sum
      intro i hi
      have il := Finset.mem_range.mp hi
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) (abs_nonneg _)
    _ = (∑ i ∈ range j,|c i|)*t^(j-1) := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr jm) (by simp))
      (pow_nonneg tn _)

theorem leading_coefficient_sign (c : ℕ→ℤ) {t : ℤ} (ht : 1 ≤ t) (j : ℕ)
    (small : (∑ i ∈ range j,|c i|) < t) (hc : c j ≠ 0) :
    lowTerms c t (j+1) < 0 ↔ c j < 0 := by
  have tp : 0 < t := by omega
  have below : |lowTerms c t j| < t^j := by
    by_cases j0 : j=0
    · simp [j0,lowTerms]
    have v := mul_lt_mul_of_pos_right small (pow_pos tp (j-1))
    have form : t*t^(j-1)=t^j := by
      rw [mul_comm,←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ j)]
    exact (abs_lowTerms_le c ht (le_rfl : j ≤ j)).trans_lt (v.trans_eq form)
  have bounds := abs_lt.mp below
  have add : lowTerms c t (j+1)=lowTerms c t j+c j*t^j := Finset.sum_range_succ _ _
  rw [add]
  constructor
  · intro neg
    by_contra! positive
    have unit : 1 ≤ c j := by omega
    have ge := mul_le_mul_of_nonneg_right unit (pow_nonneg tp.le j)
    linarith
  · intro negative
    have unit : c j ≤ -1 := by omega
    have le := mul_le_mul_of_nonneg_right unit (pow_nonneg tp.le j)
    linarith

theorem polynomial_cut {p n s d j h : ℕ} (pp : 1 < p) (c : ℕ→ℤ)
    (slo : s*j < h) (shi : h ≤ s*(j+1)) (jd : j ≤ d)
    (small : 2*(∑ i ∈ range (d+1),|c i|) < (p:ℤ))
    (repr : (n:ℤ)=lowTerms c ((p:ℤ)^s) (d+1)) :
    p^h ≤ n%p^h+n%p^h ↔ lowTerms c ((p:ℤ)^s) (j+1) < 0 := by
  let t : ℤ := (p:ℤ)^s
  let lo := lowTerms c t (j+1)
  have p1 : (1:ℤ) ≤ p := by exact_mod_cast pp.le
  have ppos : (0:ℤ) < p := by omega
  have t1 : 1 ≤ t := one_le_pow₀ p1
  have tp : 0 < t := by omega
  have abs : |lo| ≤ (∑ i ∈ range (d+1),|c i|)*t^j := by
    simpa [lo] using abs_lowTerms_le c t1 (Nat.succ_le_succ jd)
  have bound := abs_le.mp abs
  have scale := mul_lt_mul_of_pos_right small (pow_pos tp j)
  have zPow : (p:ℤ)*t^j=(p:ℤ)^(s*j+1) := by
    rw [show t^j=(p:ℤ)^(s*j) by dsimp [t]; rw [pow_mul],pow_succ,mul_comm]
  have up : (p:ℤ)*t^j ≤ (p:ℤ)^h :=
    zPow.trans_le (pow_le_pow_right₀ p1 (by omega))
  have fit : -(p:ℤ)^h < 2*lo ∧ 2*lo < (p:ℤ)^h := by constructor <;> linarith
  let D := range (d+1)
  let E := range (j+1)
  have sub : E ⊆ D := Finset.range_subset_range.mpr (Nat.succ_le_succ jd)
  have tailDiv : (p:ℤ)^h ∣ ∑ i ∈ D\E,c i*t^i := by
    apply Finset.dvd_sum
    intro i hi
    have ii : j+1 ≤ i := by
      have h := (Finset.mem_sdiff.mp hi).2
      simpa [E] using h
    have exponent := shi.trans (Nat.mul_le_mul_left s ii)
    have equ : t^i=(p:ℤ)^(s*i) := by rw [pow_mul]
    rw [equ]
    exact (pow_dvd_pow _ exponent).mul_left (c i)
  obtain ⟨q,hq⟩ := tailDiv
  have split : (n:ℤ) = (∑ i ∈ D\E,c i*t^i)+lo :=
    repr.trans (Finset.sum_sdiff sub (f:=fun i => c i*t^i)).symm
  rw [hq,add_comm] at split
  have fit' : -((p^h:ℕ):ℤ) < 2*lo ∧ 2*lo < ((p^h:ℕ):ℤ) := by exact_mod_cast fit
  have repr' : (n:ℤ)=lo+((p^h:ℕ):ℤ)*q := by push_cast; exact split
  exact one_cut (pow_pos (by omega) h) fit' repr'

end Erdos396SignedCarry

#print axioms Erdos396SignedCarry.leading_coefficient_sign
#print axioms Erdos396SignedCarry.polynomial_cut
