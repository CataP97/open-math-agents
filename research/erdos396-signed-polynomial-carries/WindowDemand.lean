import PowerShift
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Intervals

/-! In a short window around a multiple of a prime power, the other
valuation demands depend only on the distances from that multiple. -/

namespace Erdos396PowerShift

open Finset

private theorem valuation_lt_power {p n e : ℕ} (pr : p.Prime)
    (positive : 0 < n) (missing : ¬p^e ∣ n) : n.factorization p < e := by
  by_contra! large
  exact missing ((pr.pow_dvd_iff_le_factorization positive.ne').mpr large)

theorem valuation_at_distance {p x d t e : ℕ} (pr : p.Prime)
    (dp : 0 < d) (tp : 0 < t) (anchor : p^e ∣ x) (short : d < p^e)
    (difference : t=x+d ∨ x=t+d) : t.factorization p=d.factorization p := by
  have from_two {m : ℕ} (xc : m ∣ x) (tc : m ∣ t) : m ∣ d := by
    rcases difference with h|h
    · have idx : t-x=d := by omega
      simpa only [idx] using Nat.dvd_sub tc xc
    · have idx : x-t=d := by omega
      simpa only [idx] using Nat.dvd_sub xc tc
  have to_two {m : ℕ} (xc : m ∣ x) (dc : m ∣ d) : m ∣ t := by
    rcases difference with h|h
    · exact h.symm ▸ dvd_add xc dc
    · have idx : x-d=t := by omega
      simpa only [idx] using Nat.dvd_sub xc dc
  have no : ¬p^e ∣ d := fun h => (not_le_of_gt short) (Nat.le_of_dvd dp h)
  have at_t := valuation_lt_power pr tp (fun h => no (from_two anchor h))
  have at_d := valuation_lt_power pr dp no
  have vt := pr.pow_dvd_iff_le_factorization (k:=t.factorization p) tp.ne'
  have vd := pr.pow_dvd_iff_le_factorization (k:=d.factorization p) dp.ne'
  apply le_antisymm
  · apply (pr.pow_dvd_iff_le_factorization dp.ne').mp
    exact from_two ((pow_dvd_pow p at_t.le).trans anchor) (vt.mpr le_rfl)
  · apply (pr.pow_dvd_iff_le_factorization tp.ne').mp
    exact to_two ((pow_dvd_pow p at_d.le).trans anchor) (vd.mpr le_rfl)

private theorem factorial_valuation (p n : ℕ) :
    n.factorial.factorization p = ∑ d ∈ range n,(d+1).factorization p := by
  rw [Nat.factorial_eq_prod_range_add_one]
  exact Nat.factorization_prod_apply (fun d _ => Nat.succ_ne_zero d)

/-- A window of i+j+1 entries centered at x has an exact prime demand. -/
theorem window_demand {p x i j e : ℕ} (pr : p.Prime) (positive : j < x)
    (anchor : p^e ∣ x) (short : i+j < p^e) :
    ((x+i).descFactorial (i+j+1)).factorization p =
      x.factorization p + i.factorial.factorization p + j.factorial.factorization p := by
  rw [Nat.descFactorial_eq_prod_range,Nat.factorization_prod_apply (by
    intro d hd
    have := Finset.mem_range.mp hd
    omega)]
  rw [show i+j+1=i+1+j by omega,Finset.sum_range_add,Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel]
  have back (d : ℕ) (dd : d < i) :
      (x+i-d).factorization p=(i-1-d+1).factorization p := by
    have pos : 0 < x+i-d := by omega
    apply valuation_at_distance pr (by omega) pos anchor (by omega)
    exact Or.inl (by omega)
  have front (d : ℕ) (dd : d < j) :
      (x+i-(i+1+d)).factorization p=(d+1).factorization p := by
    have pos : 0 < x+i-(i+1+d) := by omega
    apply valuation_at_distance pr (by omega) pos anchor (by omega)
    exact Or.inr (by omega)
  have rear_sum : (∑ d ∈ range i,(x+i-d).factorization p)=i.factorial.factorization p := calc
    _ = ∑ d ∈ range i,(i-1-d+1).factorization p :=
      Finset.sum_congr rfl (fun d hd => back d (Finset.mem_range.mp hd))
    _ = ∑ d ∈ range i,(d+1).factorization p :=
      Finset.sum_range_reflect (fun d : ℕ => (d+1).factorization p) i
    _ = _ := (factorial_valuation p i).symm
  have front_sum : (∑ d ∈ range j,(x+i-(i+1+d)).factorization p)=j.factorial.factorization p :=
    (Finset.sum_congr rfl (fun d hd => front d (Finset.mem_range.mp hd))).trans
      (factorial_valuation p j).symm
  rw [rear_sum,front_sum]
  ac_rfl

/-- A sufficient local carry inequality for a prime shared by several window entries. -/
theorem pay_window_prime {p x i j e levels : ℕ} (pr : p.Prime) (positive : j < x)
    (anchor : p^e ∣ x) (short : i+j < p^e) (cut : e+1 ≤ levels)
    (upper : (x+i)+(x+i) < p^levels)
    (paid : x.factorization p+i.factorial.factorization p+j.factorial.factorization p ≤ 
      x.centralBinom.factorization p+i.centralBinom.factorization p) :
    ((x+i).descFactorial (i+j+1)).factorization p ≤ (x+i).centralBinom.factorization p := by
  rw [window_demand pr positive anchor short]
  exact paid.trans (valuation_add pr anchor (by omega) cut upper)

end Erdos396PowerShift

#print axioms Erdos396PowerShift.valuation_at_distance
#print axioms Erdos396PowerShift.window_demand
#print axioms Erdos396PowerShift.pay_window_prime
