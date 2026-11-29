import PolynomialSupply
import WindowDemand
import Mathlib.Data.Nat.Prime.Factorial

/-! The first nonconstant coefficient supplies the full demand at a large prime. -/

namespace Erdos396SignedCarry
open Finset

private theorem signed_unit_valuation {p x e : ℕ} {u : ℤ} (pr : p.Prime)
    (pos : 0 < x) (shape : (x:ℤ) = (p:ℤ)^e*u) (unit : ¬ (p:ℤ) ∣ u) :
    x.factorization p=e := by
  have pp : (0:ℤ) < p := by exact_mod_cast pr.pos
  have ppow : (0:ℤ) < (p:ℤ)^e := pow_pos pp _
  have up : 0 < u := by
    by_contra! neg
    have prod := mul_nonpos_of_nonneg_of_nonpos ppow.le neg
    have xp : (0:ℤ) < x := by exact_mod_cast pos
    omega
  let a := u.toNat
  have ua : (a:ℤ)=u := Int.toNat_of_nonneg up.le
  have ap : 0 < a := by exact_mod_cast (show (0:ℤ) < a by rwa [ua])
  have form : x=p^e*a := by
    have lift : (x:ℤ)=(p:ℤ)^e*(a:ℤ) := by rwa [ua]
    exact_mod_cast lift
  have unitNat : ¬ p ∣ a := by
    intro div
    apply unit
    rw [←ua]
    exact Int.natCast_dvd_natCast.mpr div
  rw [form,Nat.factorization_mul (pow_ne_zero _ pr.ne_zero) ap.ne',
    Finsupp.add_apply,Nat.factorization_pow_self pr,Nat.factorization_eq_zero_of_not_dvd unitNat,add_zero]

theorem polynomial_anchor {p n i s d m : ℕ} (pr : p.Prime) (sp : 0 < s)
    (ipos : i < n) (mp : 0 < m) (md : m ≤ d) (c : ℕ→ℤ) (ci : c 0=(i:ℤ))
    (zero : ∀ j, 0 < j → j < m → c j=0) (nonzero : c m ≠ 0)
    (small : 2*(∑ j ∈ range (d+1),|c j|) < (p:ℤ))
    (repr : (n:ℤ)=lowTerms c ((p:ℤ)^s) (d+1)) :
    p^(s*m) ∣ n-i ∧ (n-i).factorization p=s*m := by
  let t : ℤ := (p:ℤ)^s
  have front : lowTerms c t (m+1)=(i:ℤ)+c m*t^m := by
    rw [lowTerms,Finset.sum_range_succ,Finset.sum_eq_single 0]
    · simp [ci]
    · intro j hj jne
      rw [zero j (by omega) (Finset.mem_range.mp hj),zero_mul]
    · intro nmem
      exact (nmem (Finset.mem_range.mpr mp)).elim
  let D := range (d+1)
  let E := range (m+1)
  have sub : E ⊆ D := Finset.range_subset_range.mpr (Nat.succ_le_succ md)
  have tail : t^(m+1) ∣ ∑ j ∈ D \ E,c j*t^j := by
    apply Finset.dvd_sum
    intro j hj
    have bound : m+1 ≤ j := by
      have notSmall := (Finset.mem_sdiff.mp hj).2
      simpa [E] using notSmall
    exact (pow_dvd_pow t bound).mul_left (c j)
  obtain ⟨q,form⟩ := tail
  have nform : (n:ℤ)= (∑j ∈ D \ E,c j*t^j)+lowTerms c t (m+1) :=
    repr.trans (Finset.sum_sdiff sub (f:=fun j => c j*t^j)).symm
  have tp : t^m=(p:ℤ)^(s*m) := by rw [pow_mul]
  have h : ((n-i:ℕ):ℤ)=(p:ℤ)^(s*m)*(c m+t*q) := by
    rw [Nat.cast_sub ipos.le,nform,form,front,←tp,pow_succ]
    ring
  have constant : (p:ℤ) ∣ t*q := by
    have div : (p:ℤ) ∣ t := dvd_pow_self _ sp.ne'
    exact div.mul_right _
  have nobase : ¬ (p:ℤ) ∣ c m := by
    intro cm
    have cap : |c m| ≤ ∑ j ∈ range (d+1),|c j| :=
      Finset.single_le_sum (f:=fun j => |c j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le md))
    have nat := Int.natAbs_le_of_dvd_ne_zero cm nonzero
    have cast : (p:ℤ) ≤ |c m| := by
      rw [←Int.natCast_natAbs]
      exact_mod_cast nat
    linarith
  have no : ¬ (p:ℤ) ∣ c m+t*q := fun yes => nobase (by
    simpa using Int.dvd_sub yes constant)
  refine ⟨Int.natCast_dvd_natCast.mp ⟨c m+t*q,by rw [Nat.cast_pow]; exact h⟩,?_⟩
  exact signed_unit_valuation pr (by omega) h no

theorem polynomial_prime_paid {p n i s d m w : ℕ} (pr : p.Prime) (sp : 0 < s)
    (iw : i ≤ w) (wn : w < n) (wp : w < p) (mp : 0 < m) (md : m ≤ d)
    (c : ℕ→ℤ) (ci : c 0=(i:ℤ))
    (zero : ∀ j, 0 < j → j < m → c j=0) (nonzero : c m ≠ 0)
    (small : 2*(∑ j ∈ range (d+1),|c j|) < (p:ℤ))
    (repr : (n:ℤ)=lowTerms c ((p:ℤ)^s) (d+1)) :
    (n.descFactorial (w+1)).factorization p ≤ n.centralBinom.factorization p ↔ 
      m ≤ ((range d).filter (fun j => lowTerms c ((p:ℤ)^s) (j+1) < 0)).card := by
  obtain ⟨anchor,ac⟩ := polynomial_anchor pr sp (by omega) mp md c ci zero nonzero small repr
  let j := w-i
  have jN : j < n-i := by dsimp [j]; omega
  have nx : n-i+i=n := by omega
  have wx : i+j=w := by dsimp [j]; omega
  have pm : p ≤ p^(s*m) := by
    have large : 1 ≤ s*m := Nat.mul_pos sp mp
    simpa using pow_le_pow_right₀ pr.one_lt.le large
  have demand := Erdos396PowerShift.window_demand pr (e:=s*m) (i:=i) jN anchor
    (show i+j < p^(s*m) by rw [wx]; exact wp.trans_le pm)
  rw [nx,wx,ac] at demand
  have none (r : ℕ) (lt : r < p) : r.factorial.factorization p=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hd => (Nat.not_le_of_lt lt) (pr.dvd_factorial.mp hd))
  rw [none i (by omega),none j (by dsimp [j]; omega),add_zero,add_zero] at demand
  rw [demand,polynomial_supply pr sp c small repr]
  constructor
  · intro paid
    by_contra! low
    exact (not_lt_of_ge paid) (Nat.mul_lt_mul_of_pos_left low sp)
  · intro fits
    exact Nat.mul_le_mul_left s fits

end Erdos396SignedCarry

#print axioms Erdos396SignedCarry.polynomial_anchor
#print axioms Erdos396SignedCarry.polynomial_prime_paid
