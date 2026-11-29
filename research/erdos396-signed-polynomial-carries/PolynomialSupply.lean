import PolynomialCut
import Mathlib.Data.Finset.Prod

/-! The carry count is the block length times the number of negative prefixes. -/

namespace Erdos396SignedCarry
open Finset

theorem polynomial_supply {p n s d : ℕ} (pr : p.Prime) (spos : 0 < s) (c : ℕ→ℤ)
    (small : 2*(∑ i ∈ range (d+1),|c i|) < (p:ℤ))
    (repr : (n:ℤ)=lowTerms c ((p:ℤ)^s) (d+1)) :
    n.centralBinom.factorization p =
      s*((range d).filter fun j => lowTerms c ((p:ℤ)^s) (j+1) < 0).card := by
  let t : ℤ := (p:ℤ)^s
  have p1 : (1:ℤ) ≤ p := by exact_mod_cast pr.one_lt.le
  have t1 : 1 ≤ t := one_le_pow₀ p1
  have tp : 0 < t := by omega
  have high := abs_lowTerms_le c t1 (le_rfl : d+1 ≤ d+1)
  have bound : (n:ℤ) ≤ (∑i ∈ range (d+1),|c i|)*t^d := by
    rw [show (n:ℤ)=lowTerms c t (d+1) from repr]
    have h : |lowTerms c t (d+1)| ≤ (∑i ∈ range (d+1),|c i|)*t^d := by simpa using high
    exact (le_abs_self _).trans h
  have prod := mul_lt_mul_of_pos_right small (pow_pos tp d)
  have upper : n+n < p^(s*d+1) := by
    have hh : (n:ℤ)+n < (p:ℤ)^(s*d+1) := by
      rw [pow_succ,pow_mul]
      change (n:ℤ)+n < t^d*p
      nlinarith
    exact_mod_cast hh
  let U := (range d).filter fun j => lowTerms c t (j+1) < 0
  let V := (Ico 1 (s*d+1)).filter fun h => p^h ≤ n%p^h+n%p^h
  have equal : (U ×ˢ range s).card=V.card := by
    apply Finset.card_bij (fun z _ => s*z.1+z.2+1)
    · rintro ⟨j,o⟩ hz
      obtain ⟨hu,ho⟩ := Finset.mem_product.mp hz
      obtain ⟨hj,hneg⟩ := Finset.mem_filter.mp hu
      have jl := Finset.mem_range.mp hj
      have ol := Finset.mem_range.mp ho
      have hm : s*(j+1) ≤ s*d := Nat.mul_le_mul_left s (Nat.succ_le_of_lt jl)
      have h1 : s*j < s*j+o+1 := by omega
      have h2 : s*j+o+1 ≤ s*(j+1) := by rw [Nat.mul_add,mul_one]; omega
      have hx : s*j+o+1 ∈ Ico 1 (s*d+1) := Finset.mem_Ico.mpr ⟨by omega,Nat.lt_succ_of_le (h2.trans hm)⟩
      exact Finset.mem_filter.mpr ⟨hx,(polynomial_cut pr.one_lt c h1 h2 (by omega) small repr).mpr hneg⟩
    · rintro ⟨j,o⟩ hz ⟨j',o'⟩ hz' same
      change s*j+o+1=s*j'+o'+1 at same
      have h := Finset.mem_range.mp (Finset.mem_product.mp hz).2
      have h' := Finset.mem_range.mp (Finset.mem_product.mp hz').2
      have q (j a : ℕ) (lt : a < s) : (s*j+a+1-1)/s=j := by
        rw [Nat.add_sub_cancel,add_comm,Nat.add_mul_div_left _ _ spos,Nat.div_eq_of_lt lt,zero_add]
      have upper := congrArg (fun v : ℕ => (v-1)/s) same
      rw [q j o h,q j' o' h'] at upper
      subst j'
      have second : o=o' := by omega
      subst o'
      rfl
    · intro h hh
      obtain ⟨rangeH,paid⟩ := Finset.mem_filter.mp hh
      obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp rangeH
      let j := (h-1)/s
      let o := (h-1)%s
      have ol : o < s := Nat.mod_lt _ spos
      have decomp : s*j+o+1=h := by
        have v := Nat.div_add_mod (h-1) s
        dsimp [j,o]
        omega
      have boundJ : j < d := (Nat.div_lt_iff_lt_mul spos).mpr (by rw [mul_comm]; omega)
      have hs1 : s*j < h := by omega
      have hs2 : h ≤ s*(j+1) := by rw [Nat.mul_add,mul_one]; omega
      have neg := (polynomial_cut pr.one_lt c hs1 hs2 (by omega) small repr).mp paid
      refine ⟨(j,o),Finset.mem_product.mpr ⟨?_,Finset.mem_range.mpr ol⟩,decomp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr boundJ,neg⟩
  have val : n.centralBinom.factorization p=V.card :=
    Erdos396PowerShift.central_valuation pr upper
  rw [val,←equal,Finset.card_product,Finset.card_range,mul_comm]

end Erdos396SignedCarry

#print axioms Erdos396SignedCarry.polynomial_supply
