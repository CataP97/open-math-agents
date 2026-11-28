import Erdos396AdjacentFactors
import PolynomialPrimeDensity

/-! The factorizable high-prime offsets of the quartic family in Erdős #396. -/

namespace Erdos396QuarticLargeFactors

open Finset
open Erdos396PolynomialPrimeDensity (quarticEndpoint square_mod_sixteen_of_odd)
open Erdos396AdjacentFactors (adjacent_factors_supply)

/-- The three offsets where the larger raw factor is even. -/
def goodOffsets (t : ℕ) : Finset ℕ :=
  if t^2%16=1 then {0,3,10} else {1,6,15}

theorem good_offsets_card (t : ℕ) : (goodOffsets t).card = 3 := by
  unfold goodOffsets
  split <;> decide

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
  have hWidth : 18 ≤ p := by omega
  have hResidue := Erdos396ModeratePrimeTails.offset_eq_remainder
    (hiRange.trans_le hWindow).le (hiRange.trans_le hWidth) hDiv
  rw [Erdos396OutputTails.window_factorization_unique hWindow hWidth hiRange hResidue]
  have hSmall : (quarticEndpoint t-i).factorization p ≤ 1 := by
    by_contra! hMore
    exact hNoSquare ((hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega))
  exact hSmall.trans (hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero _) hSupply)

#print axioms quartic_factors_at_good_offset
#print axioms quartic_large_prime_at_good_offset
#print axioms quartic_good_offset_window_valuation

end Erdos396QuarticLargeFactors
