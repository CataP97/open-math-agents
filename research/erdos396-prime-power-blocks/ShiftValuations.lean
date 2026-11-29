import HalfOfCofactors

/-! Apply the cofactor count to an entire descending window at one prime. -/

namespace Erdos396ReflectedCarries

open Finset

theorem window_valuation_unique_offset {p e q i w : ℕ} (hp : p.Prime) (he : 0 < e)
    (hi : i < w) (hw : w < p) (hUnit : ¬p ∣ q) :
    padicValNat p ((p^e*q+i).descFactorial w) = e := by
  let n := p^e*q+i
  have hQPos : 0 < q := Nat.pos_of_ne_zero (fun h => hUnit (h ▸ dvd_zero p))
  have hPower : p ≤ p^e := by
    simpa only [pow_one] using (Nat.pow_le_pow_right hp.pos (show 1 ≤ e by omega))
  have hBig : w ≤ n := hw.le.trans (hPower.trans
    ((Nat.le_mul_of_pos_right _ hQPos).trans (Nat.le_add_right _ _)))
  have hDvd : p ∣ p^e*q := by
    have : p ∣ p^e := by simpa only [pow_one] using (pow_dvd_pow p (show 1 ≤ e by omega))
    exact this.mul_right _
  have hEnd : n%p=i := by
    dsimp only [n]
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hDvd,zero_add,Nat.mod_mod,
      Nat.mod_eq_of_lt (hi.trans hw)]
  have hOther (j : ℕ) (hj : j ∈ range w) (hJ : j ≠ i) : (n-j).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hDiv
    have hRange := mem_range.mp hj
    have hJp : j < p := hRange.trans hw
    have hSum : n-j+j=n := Nat.sub_add_cancel (hRange.le.trans hBig)
    have hRem : n%p=j := by
      rw [← hSum,Nat.add_mod,Nat.mod_eq_zero_of_dvd hDiv,zero_add,Nat.mod_mod,
        Nat.mod_eq_of_lt hJp]
    exact hJ (hRem.symm.trans hEnd)
  have hShift : n-i = p^e*q := by dsimp only [n]; omega
  change padicValNat p (n.descFactorial w) = e
  rw [← Nat.factorization_def _ hp, Nat.descFactorial_eq_prod_range,
    Nat.factorization_prod_apply (fun j hj => by
      have hRange := mem_range.mp hj
      omega),
    sum_eq_single i hOther (fun h => (h (mem_range.mpr hi)).elim), hShift,
    Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hQPos.ne',
    Finsupp.add_apply, Nat.factorization_pow_self hp,
    Nat.factorization_eq_zero_of_not_dvd hUnit, add_zero]

/-- At the middle carry threshold, exactly half the locally admissible
residue classes satisfy the p-valuation test for the whole window. -/
theorem exactly_half_of_window_residues {p s e i w : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hOdd : Odd p) (he : 0 < e) (hs : s+1=2*e)
    (hi : i < w) (hw : w < p) (hOffset : 2*i < p) :
    2*((unitCofactors p s).filter (fun q =>
      padicValNat p ((p^e*q+i).descFactorial w) ≤
        padicValNat p (p^e*q+i).centralBinom)).card = p^(s-1)*(p-1) := by
  have hSets : (unitCofactors p s).filter (fun q =>
      padicValNat p ((p^e*q+i).descFactorial w) ≤
        padicValNat p (p^e*q+i).centralBinom) = sufficientCofactors p s e := by
    ext q
    simp only [sufficientCofactors,mem_filter]
    refine and_congr_right (fun hq => ?_)
    have hUnit := hq.2
    rw [window_valuation_unique_offset hp he hi hw hUnit]
    have hVal : padicValNat p (p^e*q+i).centralBinom = padicValNat p q.centralBinom := by
      simpa only [← Nat.factorization_def _ hp] using
        (Erdos396PrimePowerBlocks.central_binomial_small_offset (m := q) hp he hOffset)
    rw [hVal]
  rw [hSets]
  exact exactly_half_of_unit_cofactors hp hp3 hOdd hs

#print axioms window_valuation_unique_offset
#print axioms exactly_half_of_window_residues

end Erdos396ReflectedCarries
