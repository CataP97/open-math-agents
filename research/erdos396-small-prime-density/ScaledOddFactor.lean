import Erdos396PrimePowerBlocks
import OddSquareResidues

/-! Carry criteria when the scale of a factored offset is divisible by four. -/

namespace Erdos396ScaledOddFactor

open Finset
open Erdos396PrimePowerBlocks (central_binomial_block central_binomial_small_offset)

/-- If b=p*k is odd and M*a=b±d, the second digit is in the
carry half exactly when the odd square k^2 modulo M is in the upper
half. The condition on d keeps the correction below one digit. -/
theorem odd_factor_digit {p a b d k M : ℕ}
    (hp : 0 < p) (hMPos : 0 < M) (hM4 : 4 ∣ M)
    (hOdd : Odd b) (hFact : b = p*k) (hBalance : M*a=b+d ∨ b=M*a+d)
    (hSmall : d*b < p^2) :
    ∃ u : ℕ, a*k = p*(k^2/M)+u ∧ u < p ∧
      (p ≤ 2*u ↔ M ≤ 2*(k^2%M)) := by
  let m := k^2/M
  let r := k^2%M
  have hkOdd := (Nat.odd_mul.mp (hFact ▸ hOdd)).2
  obtain ⟨l, hl⟩ := hM4
  have hTwoDvd : 2 ∣ M := ⟨2*l, by omega⟩
  have hrOdd : r%2=1 := by
    dsimp [r]
    rw [Nat.mod_mod_of_dvd _ hTwoDvd]
    exact Nat.odd_iff.mp (show Odd (k^2) from hkOdd.pow)
  have hrLt : r < M := Nat.mod_lt _ hMPos
  have hCorrection : d*k < p := by
    apply (Nat.mul_lt_mul_left hp).mp
    calc
      p*(d*k) = d*b := by rw [hFact]; ring
      _ < p^2 := hSmall
      _ = p*p := pow_two p
  have hDecomp : p*k^2 = M*(p*m)+p*r := by
    have h := Nat.mod_add_div (k^2) M
    change r+M*m = k^2 at h
    rw [← h]
    ring
  have hSigned :
      M*(a*k)=M*(p*m)+p*r+d*k ∨ M*(a*k)+d*k=M*(p*m)+p*r := by
    rcases hBalance with hPlus | hMinus
    · apply Or.inl
      calc
        _ = (M*a)*k := by ring
        _ = (b+d)*k := by rw [hPlus]
        _ = p*k^2+d*k := by rw [hFact]; ring
        _ = _ := by rw [hDecomp]
    · apply Or.inr
      calc
        _ = (M*a+d)*k := by ring
        _ = b*k := by rw [← hMinus]
        _ = p*k^2 := by rw [hFact]; ring
        _ = _ := hDecomp
  have hrMin : p ≤ p*r := by
    simpa only [mul_one] using Nat.mul_le_mul_left p (show 1 ≤ r by omega)
  have hrMax : p*r+p ≤ p*M := by
    simpa only [Nat.mul_add, mul_one] using Nat.mul_le_mul_left p (show r+1 ≤ M by omega)
  have hStart : p*m ≤ a*k := by
    apply le_of_mul_le_mul_left (a := M) _ hMPos
    rcases hSigned <;> omega
  have hEnd : a*k < p*m+p := by
    apply (Nat.mul_lt_mul_left hMPos).mp
    rw [Nat.mul_add, mul_comm M p]
    rcases hSigned <;> omega
  let u := a*k-p*m
  have hRep : a*k = p*m+u := (Nat.add_sub_of_le hStart).symm
  have huLt : u < p := by omega
  have huSigned : M*u=p*r+d*k ∨ M*u+d*k=p*r := by
    rw [hRep, Nat.mul_add] at hSigned
    rcases hSigned with hPos | hNeg
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  refine ⟨u, hRep, huLt, ?_⟩
  change p ≤ 2*u ↔ M ≤ 2*r
  have hScale : M*(2*u) = 2*(M*u) := by ring
  constructor
  · intro hCarry
    by_contra! hLow
    have hMargin : 2*r+2 ≤ M := by omega
    have hScaledR := Nat.mul_le_mul_left p hMargin
    rw [show p*(2*r+2)=2*(p*r)+2*p by ring] at hScaledR
    have hScaledU := Nat.mul_le_mul_left M hCarry
    rw [hScale, mul_comm M p] at hScaledU
    rcases huSigned <;> omega
  · intro hCarry
    by_contra! hLow
    have hMargin : M+2 ≤ 2*r := by omega
    have hScaledR := Nat.mul_le_mul_left p hMargin
    rw [show p*(M+2)=p*M+2*p by ring, show p*(2*r)=2*(p*r) by ring] at hScaledR
    have hScaledU := (Nat.mul_lt_mul_left hMPos).mpr hLow
    rw [hScale, mul_comm M p] at hScaledU
    rcases huSigned <;> omega

private theorem single_digit_valuation {p u : ℕ} (hp : p.Prime) (hu : u < p) :
    u.centralBinom.factorization p = if p ≤ 2*u then 1 else 0 := by
  by_cases hZero : u = 0
  · subst u
    have hpNe : p ≠ 0 := by omega
    simp [hpNe]
  have hSmall : u+u < p^2 := by
    rw [pow_two]
    exact (show u+u < 2*p by omega).trans_le (Nat.mul_le_mul_right p hp.two_le)
  have hLog : Nat.log p (u+u) < 2 :=
    (Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).mpr hSmall
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hLog]
  have hSet : Ico 1 2 = ({1} : Finset ℕ) := by decide
  rw [hSet, filter_singleton]
  simp only [pow_one, Nat.mod_eq_of_lt hu, ← two_mul]
  by_cases hCarry : p ≤ 2*u <;> simp [hCarry]

/-- Under the cube bound, the second digit is the only possible carry.
The odd-square residue therefore gives the complete valuation. -/
theorem valuation_scaled_odd_factor {p a b d k M i : ℕ}
    (hp : p.Prime) (hMPos : 0 < M) (hM4 : 4 ∣ M)
    (hOdd : Odd b) (hFact : b = p*k) (hBalance : M*a=b+d ∨ b=M*a+d)
    (hSmall : d*b < p^2) (hCube : b^2 < p^3) (hi : 2*i < p) :
    (a*b+i).centralBinom.factorization p = if M ≤ 2*(k^2%M) then 1 else 0 := by
  obtain ⟨u, hRep, hu, hCarry⟩ := odd_factor_digit hp.pos hMPos hM4 hOdd hFact hBalance hSmall
  let m := k^2/M
  have hPrimeSq : 0 < p^2 := pow_pos hp.pos _
  have hkSmall : k^2 < p := by
    apply (Nat.mul_lt_mul_left hPrimeSq).mp
    calc
      _ = b^2 := by rw [hFact]; ring
      _ < p^3 := hCube
      _ = _ := pow_succ p 2
  have hMge : 4 ≤ M := Nat.le_of_dvd hMPos hM4
  have hmBound : 4*m ≤ k^2 := calc
    _ ≤ M*m := Nat.mul_le_mul_right m hMge
    _ ≤ k^2 := Nat.mul_div_le _ _
  have hHighZero : m.centralBinom.factorization p = 0 :=
    Nat.factorization_centralBinom_eq_zero_of_two_mul_lt (by omega)
  have hTailZero : (2*m+1).factorization p = 0 :=
    Nat.factorization_eq_zero_of_lt (by have := hp.two_le; omega)
  have hStrip :
      (a*b+i).centralBinom.factorization p = (a*k).centralBinom.factorization p := by
    rw [show a*b+i=p^1*(a*k)+i by rw [hFact, pow_one]; ring]
    exact central_binomial_small_offset hp (by decide) hi
  have hBlock :
      (p*m+u).centralBinom.factorization p = u.centralBinom.factorization p := by
    have h := central_binomial_block hp 1 m u (by simpa only [pow_one] using hu)
    simpa only [pow_one, hHighZero, hTailZero, ite_self, zero_add, add_zero] using h
  have hRep' : a*k = p*m+u := hRep
  rw [hStrip, hRep', hBlock, single_digit_valuation hp hu]
  simp only [hCarry]

/-- At the four lower-half scales, these sufficiently large primes
receive no supply. -/
theorem valuation_zero_for_lower_scales {p a b d k M i : ℕ}
    (hp : p.Prime) (hScale : M=4 ∨ M=8 ∨ M=20 ∨ M=24)
    (hOdd : Odd b) (hFact : b = p*k) (hBalance : M*a=b+d ∨ b=M*a+d)
    (hSmall : d*b < p^2) (hCube : b^2 < p^3) (hi : 2*i < p) :
    (a*b+i).centralBinom.factorization p = 0 := by
  have hkOdd := (Nat.odd_mul.mp (hFact ▸ hOdd)).2
  have hM4 : 4 ∣ M := by rcases hScale with rfl | rfl | rfl | rfl <;> decide
  have hMPos : 0 < M := by omega
  have hLower := (odd_square_always_lower_iff hMPos hM4).mpr hScale k hkOdd
  rw [valuation_scaled_odd_factor hp hMPos hM4 hOdd hFact hBalance hSmall hCube hi,
    if_neg (not_le_of_gt hLower)]

/-- Every other positive multiple of four admits a supply example
at arbitrarily large primes, already in the orientation Ma=b+d. -/
theorem exists_scaled_odd_factor_supply {M : ℕ} (hPos : 0 < M) (hFour : 4 ∣ M)
    (hOther : ¬ (M=4 ∨ M=8 ∨ M=20 ∨ M=24)) (P : ℕ) :
    ∃ p k a b d : ℕ, P ≤ p ∧ p.Prime ∧ Odd b ∧ b=p*k ∧ M*a=b+d ∧
      d*b < p^2 ∧ b^2 < p^3 ∧ (a*b).centralBinom.factorization p = 1 := by
  have hSome : ¬ ∀ k : ℕ, Odd k → 2*(k^2%M)<M :=
    fun h => hOther ((odd_square_always_lower_iff hPos hFour).mp h)
  push Not at hSome
  obtain ⟨k, hkOdd, hkCarry⟩ := hSome
  obtain ⟨p, hPrimeBig, hp⟩ := Nat.exists_infinite_primes (P+k^2+M*k+3)
  have hkP : k^2 < p := by omega
  have hMK : M*k < p := by omega
  let b := p*k
  let d := M-b%M
  let a := b/M+1
  have hb : Odd b := (hp.odd_of_ne_two (by omega)).mul hkOdd
  have hBalance : M*a=b+d := by
    have hSum := Nat.mod_add_div b M
    have hRem := Nat.mod_lt b hPos
    dsimp [a, d]
    rw [Nat.mul_add, mul_one]
    omega
  have hDk : d*k < p := (Nat.mul_le_mul_right k (Nat.sub_le _ _)).trans_lt hMK
  have hSmall : d*b < p^2 := calc
    _ = p*(d*k) := by dsimp [b]; ring
    _ < p*p := (Nat.mul_lt_mul_left hp.pos).mpr hDk
    _ = _ := (pow_two p).symm
  have hCube : b^2 < p^3 := calc
    _ = p^2*k^2 := by dsimp [b]; ring
    _ < p^2*p := (Nat.mul_lt_mul_left (pow_pos hp.pos _)).mpr hkP
    _ = _ := (pow_succ p 2).symm
  refine ⟨p, k, a, b, d, by omega, hp, hb, rfl, hBalance, hSmall, hCube, ?_⟩
  simpa only [add_zero, if_pos hkCarry] using
    valuation_scaled_odd_factor (p := p) (i := 0) hp hPos hFour hb rfl
      (Or.inl hBalance) hSmall hCube (by simpa only [mul_zero] using hp.pos)

example : (3813 : ℕ).centralBinom.factorization 41 = 0 :=
  valuation_zero_for_lower_scales (a := 31) (b := 123) (d := 1) (k := 3)
    (M := 4) (i := 0) (by decide) (Or.inl rfl) (by decide) rfl (Or.inl rfl)
    (by decide) (by decide) (by decide)

example : (984 : ℕ).centralBinom.factorization 41 = 1 := by
  have h := valuation_scaled_odd_factor (p := 41) (a := 8) (b := 123) (d := 5) (k := 3)
    (M := 16) (i := 0) (by decide) (by decide) (by decide)
    (by decide) rfl (Or.inl rfl) (by decide) (by decide) (by decide)
  exact h

#print axioms odd_factor_digit
#print axioms valuation_scaled_odd_factor
#print axioms valuation_zero_for_lower_scales
#print axioms exists_scaled_odd_factor_supply

end Erdos396ScaledOddFactor
