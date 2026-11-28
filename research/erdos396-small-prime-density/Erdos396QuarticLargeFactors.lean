import Erdos396AdjacentFactors
import PolynomialPrimeDensity

/-! The factorizable high-prime offsets of the quartic family in Erdős #396. -/

namespace Erdos396QuarticLargeFactors

open Finset
open Erdos396PolynomialPrimeDensity (quarticEndpoint)
open Erdos396AdjacentFactors (adjacent_factors_supply)

/-- The three offsets where the larger raw factor is even. -/
def goodOffsets (t : ℕ) : Finset ℕ :=
  if t^2%16=1 then {0,3,10} else {1,6,15}

theorem good_offsets_card (t : ℕ) : (goodOffsets t).card = 3 := by
  unfold goodOffsets
  split <;> decide

private theorem square_mod_sixteen_of_odd {t : ℕ} (ht : Odd t) :
    t^2%16=1 ∨ t^2%16=9 := by
  have ht2 : (t%16)%2=1 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ (16:ℕ))]
    exact Nat.odd_iff.mp ht
  have hTable : ∀ u : Fin 16, u.val%2=1 → u.val^2%16=1 ∨ u.val^2%16=9 := by
    decide +kernel
  have h := hTable ⟨t%16,Nat.mod_lt _ (by decide)⟩ ht2
  simpa only [← Nat.pow_mod] using h

private theorem good_offset_parameters {t i : ℕ} (ht : Odd t) (htLarge : 11 ≤ t)
    (hi : i ∈ goodOffsets t) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 11 ∧ d^2=1+8*i ∧ i≤15 ∧
      (t^2-69+4*d)%16=0 ∧ (t^2-69-4*d)%16=8 := by
  have ht2 : 121 ≤ t^2 := Nat.pow_le_pow_left htLarge 2
  rcases square_mod_sixteen_of_odd ht with hOne | hNine
  · simp [goodOffsets,hOne] at hi
    rcases hi with rfl | rfl | rfl
    · exact ⟨1,by decide,by decide,by decide,by decide,by omega,by omega⟩
    · exact ⟨5,by decide,by decide,by decide,by decide,by omega,by omega⟩
    · exact ⟨9,by decide,by decide,by decide,by decide,by omega,by omega⟩
  · simp [goodOffsets,hNine] at hi
    rcases hi with rfl | rfl | rfl
    · exact ⟨3,by decide,by decide,by decide,by decide,by omega,by omega⟩
    · exact ⟨7,by decide,by decide,by decide,by decide,by omega,by omega⟩
    · exact ⟨11,by decide,by decide,by decide,by decide,by omega,by omega⟩

/-- The quartic factors at each of its three selected offsets. -/
theorem quartic_factors_at_good_offset {t i : ℕ} (ht : Odd t) (htLarge : 11 ≤ t)
    (hi : i ∈ goodOffsets t) :
    ∃ a b d : ℕ, 0 < a ∧ 0 < b ∧ 0 < d ∧ d ≤ 11 ∧ i ≤ 15 ∧
      Odd b ∧ 2*a=b+d ∧ 8*(2*a) ≤ t^2 ∧ quarticEndpoint t = a*b+i := by
  obtain ⟨d,hd,hd11,hD2,hi15,hPlus,hMinus⟩ := good_offset_parameters ht htLarge hi
  let u := t^2-69
  let a := (u+4*d)/16
  let b := (u-4*d)/8
  have ht2 : 121 ≤ t^2 := Nat.pow_le_pow_left htLarge 2
  have hULarge : 52 ≤ u := by dsimp [u]; omega
  have hA : 16*a = u+4*d := by
    change (u+4*d)%16=0 at hPlus
    have hDiv := Nat.mod_add_div (u+4*d) 16
    rw [hPlus,zero_add] at hDiv
    exact hDiv
  have hBraw : 8*b = u-4*d := by
    change (u-4*d)%16=8 at hMinus
    have hRem : ((u-4*d)%16)%8=0 := by rw [hMinus]
    rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ (16:ℕ))] at hRem
    have hDiv := Nat.mod_add_div (u-4*d) 8
    rw [hRem,zero_add] at hDiv
    exact hDiv
  have hB : 8*b+4*d = u := by omega
  have hBOdd : Odd b := by
    have hRem : (8*b)%16=8 := by rw [hBraw]; exact hMinus
    exact Nat.odd_iff.mpr (by omega)
  have hProduct : 128*(a*b)+16*d^2 = u^2 := calc
    _ = (16*a)*(8*b)+(4*d)^2 := by ring
    _ = (u+4*d)*(8*b)+(4*d)^2 := by rw [hA]
    _ = (8*b+4*d)^2 := by rw [← hB]; ring
    _ = _ := by rw [hB]
  have hNumerator : u^2-16 = 128*(a*b+i) := by omega
  have hEndpoint : quarticEndpoint t = a*b+i := by
    change (u^2-16)/128 = a*b+i
    rw [hNumerator,Nat.mul_div_cancel_left _ (by decide)]
  have hSize : 8*(2*a) ≤ t^2 := by dsimp [u] at hA; omega
  exact ⟨a,b,d,by omega,by omega,hd,hd11,hi15,hBOdd,by omega,hSize,hEndpoint⟩

/-- Every large prime divisor at a selected offset occurs once in that
factor, and the binomial coefficient supplies it. -/
theorem quartic_large_prime_at_good_offset {t i p : ℕ} (ht : Odd t) (htLarge : 11 ≤ t)
    (hi : i ∈ goodOffsets t) (hp : p.Prime) (hpLarge : 34 < p)
    (hCut : 2*t^2 < p^2) (hDiv : p ∣ quarticEndpoint t-i) :
    p ∣ (quarticEndpoint t).centralBinom ∧ ¬ p^2 ∣ quarticEndpoint t-i := by
  obtain ⟨a,b,d,ha,hb,hd,hd11,hi15,hOdd,hBalanced,hSize,hN⟩ :=
    quartic_factors_at_good_offset ht htLarge hi
  have hdSize : d*(2*a) < p^2 := calc
    _ ≤ 11*(2*a) := Nat.mul_le_mul_right _ hd11
    _ ≤ 2*t^2 := by omega
    _ < _ := hCut
  rw [hN,Nat.add_sub_cancel] at hDiv ⊢
  exact adjacent_factors_supply hp ha hb hd hBalanced hOdd hdSize (by omega) hDiv

private theorem window_factorization_of_large_prime {p n w i : ℕ}
    (hWindow : w ≤ n) (hLarge : w ≤ p) (hi : i < w) (hd : p ∣ n-i) :
    (n.descFactorial w).factorization p = (n-i).factorization p := by
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply
    (fun j hj => (Nat.sub_pos_of_lt ((mem_range.mp hj).trans_le hWindow)).ne')]
  apply sum_eq_single i
  · intro j hj hjne
    have hjLt := mem_range.mp hj
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have hiMod : i ≡ n [MOD p] := (Nat.modEq_iff_dvd' (by omega)).mpr hd
    have hjMod : j ≡ n [MOD p] := (Nat.modEq_iff_dvd' (by omega : j ≤ n)).mpr h
    have hEq := hjMod.trans hiMod.symm
    exact hjne (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt ((mem_range.mp hj).trans_le hLarge),
      Nat.mod_eq_of_lt (hi.trans_le hLarge)] using hEq)
  · intro h
    exact (h (mem_range.mpr hi)).elim

/-- At a selected offset, the entire eighteen-term valuation comparison is
automatic for a prime in the stated large range. -/
theorem quartic_good_offset_window_valuation {t i p : ℕ} (ht : Odd t) (htLarge : 11 ≤ t)
    (hi : i ∈ goodOffsets t) (hp : p.Prime) (hpLarge : 34 < p)
    (hCut : 2*t^2 < p^2) (hDiv : p ∣ quarticEndpoint t-i) :
    ((quarticEndpoint t).descFactorial 18).factorization p ≤
      (quarticEndpoint t).centralBinom.factorization p := by
  have hiRange : i < 18 := by
    unfold goodOffsets at hi
    split at hi <;> simp at hi <;> omega
  have hSquare : 121 ≤ t^2 := Nat.pow_le_pow_left htLarge 2
  have hSpan : 52^2 ≤ (t^2-69)^2 := Nat.pow_le_pow_left (by omega) 2
  have hWindow : 18 ≤ quarticEndpoint t := by
    unfold quarticEndpoint
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  obtain ⟨hSupply,hNoSquare⟩ := quartic_large_prime_at_good_offset ht htLarge hi hp hpLarge hCut hDiv
  rw [window_factorization_of_large_prime hWindow (by omega) hiRange hDiv]
  have hSmall : (quarticEndpoint t-i).factorization p ≤ 1 := by
    by_contra! hMore
    exact hNoSquare ((hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega))
  exact hSmall.trans (hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero _) hSupply)

#print axioms quartic_factors_at_good_offset
#print axioms quartic_large_prime_at_good_offset
#print axioms quartic_good_offset_window_valuation

end Erdos396QuarticLargeFactors
