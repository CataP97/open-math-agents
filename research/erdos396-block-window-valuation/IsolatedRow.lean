import FirstPayment
import WindowDemand

/-! A single p-row needs at most a one-digit correction to its upper-quotient supply. -/

namespace Erdos396Window

open Nat Finset Erdos396PrimePowerBlocks

theorem one_digit_central_binom {p r : ℕ} (hp : p.Prime) (hr : r < p) :
    padicValNat p r.centralBinom = if p ≤ 2*r then 1 else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have below (z : ℕ) (h : z < p) : padicValNat p z.factorial = 0 :=
    padicValNat.eq_zero_of_not_dvd (fun hd => (not_le_of_gt h) (hp.dvd_factorial.mp hd))
  have value := central_factorial (p:=p) r
  rw [below _ hr, mul_zero, zero_add] at value
  rw [←value]
  split
  · rename_i cross
    let t := 2*r-p
    have ht : t < p := by dsimp [t]; omega
    have summation : 2*r=p*1+t := by dsimp [t]; omega
    rw [summation, padicValNat_factorial_mul_add (p:=p) 1 ht, padicValNat_factorial_mul (p:=p) 1]
    simp
  · rename_i low
    exact below _ (lt_of_not_ge low)

theorem isolated_row_demand {p e u r w : ℕ} (hp : p.Prime) (he : 0 < e) (hu : 0 < u)
    (wSmall : w ≤ p) (inside : r < w) :
    padicValNat p ((p^e*u+r).descFactorial w) = e + padicValNat p u := by
  let : Fact p.Prime := ⟨hp⟩
  let n := p^e*u+r
  have pw : p ≤ p^e := by simpa using Nat.pow_le_pow_right hp.pos he
  have pn : p^e ≤ n := by
    have scale := Nat.mul_le_mul_left (p^e) (show 1 ≤ u from hu)
    rw [Nat.mul_one] at scale
    exact scale.trans (Nat.le_add_right _ _)
  have valid : w ≤ n := wSmall.trans (pw.trans pn)
  have row : n-r=p^e*u := by dsimp [n]; omega
  have root : p ∣ n-r := by
    rw [row]
    exact (dvd_pow_self p he.ne').trans (dvd_mul_right _ _)
  have pos (i : ℕ) (hi : i ∈ range w) : n-i ≠ 0 := by
    have h := mem_range.mp hi
    omega
  have vanish (i : ℕ) (hi : i ∈ range w) (no : i≠r) : (n-i).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro dv
    have hi' := mem_range.mp hi
    by_cases oe : i ≤ r
    · have h := Nat.dvd_sub dv root
      rw [show (n-i)-(n-r)=r-i by omega] at h
      have lower := Nat.le_of_dvd (show 0 < r-i by omega) h
      omega
    · have h := Nat.dvd_sub root dv
      rw [show (n-r)-(n-i)=i-r by omega] at h
      have lower := Nat.le_of_dvd (show 0 < i-r by omega) h
      omega
  change padicValNat p (n.descFactorial w) = _
  rw [←Nat.factorization_def _ hp, Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply pos,
      Finset.sum_eq_single r (fun i hi ne => vanish i hi ne) (fun h => False.elim (h (mem_range.mpr inside))),
      Nat.factorization_def _ hp, row, padicValNat.mul (pow_ne_zero _ hp.ne_zero) hu.ne',
      padicValNat.pow, padicValNat_self, mul_one]

/-- If a prime exceeds the window width, the entire row is paid by the upper
quotient, or by the upper quotient plus a single carry in the first digit. -/
theorem isolated_row_test {p e u r w : ℕ} (hp : p.Prime) (hp2 : p≠2) (he : 0 < e)
    (hu : 0 < u) (wSmall : w ≤ p) (inside : r < w) :
    let n := p^e*u+r
    let demand := e+padicValNat p u
    let supply := padicValNat p u.centralBinom
    p^(padicValNat p (n.descFactorial w)) ∣ n.centralBinom ↔
      demand ≤ supply ∨ (demand ≤ supply+1 ∧ midpoint p 1 ≤ r) := by
  let : Fact p.Prime := ⟨hp⟩
  have early : r < p := inside.trans_le wSmall
  have pw : p ≤ p^e := by simpa using Nat.pow_le_pow_right hp.pos he
  have block : r < p^e := early.trans_le pw
  have supplyExact := central_binom_block hp e u r block
  rw [one_digit_central_binom hp early] at supplyExact
  have mid := midpoint_doubled hp hp2 1
  rw [pow_one] at mid
  dsimp only
  rw [padicValNat_dvd_iff_le (Nat.centralBinom_ne_zero _),
      isolated_row_demand hp he hu wSmall inside, supplyExact]
  by_cases digit : p ≤ 2*r
  · rw [if_pos digit]
    have start : midpoint p 1 ≤ r := by omega
    simp only [start, and_true]
    by_cases crossing : p^e ≤ 2*r
    · rw [if_pos crossing]
      have es : e=1 := by
        by_contra! h
        have pp := Nat.pow_le_pow_right hp.pos (show 2 ≤ e by omega)
        have primeLower : 2*p ≤ p^2 := by
          rw [pow_two]
          exact Nat.mul_le_mul_right _ hp.two_le
        omega
      by_cases root : p ∣ u
      · have sp : ¬p ∣ 2*u+1 := by
          intro h
          exact hp.not_dvd_one ((Nat.dvd_add_iff_right (root.mul_left 2)).mpr h)
        rw [padicValNat.eq_zero_of_not_dvd sp, add_zero]
        omega
      · rw [padicValNat.eq_zero_of_not_dvd root, es]
        omega
    · rw [if_neg crossing, add_zero]
      omega
  · have crossing : ¬p^e ≤ 2*r := fun h => digit (pw.trans h)
    have start : ¬midpoint p 1 ≤ r := by omega
    rw [if_neg digit, if_neg crossing, add_zero, add_zero]
    simp [start]

end Erdos396Window

#print axioms Erdos396Window.one_digit_central_binom
#print axioms Erdos396Window.isolated_row_demand
#print axioms Erdos396Window.isolated_row_test
