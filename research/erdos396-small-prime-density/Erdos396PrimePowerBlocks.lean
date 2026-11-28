import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring

/-! Exact base-p block recurrences and a prime-power cutoff for Erdős 396. -/

namespace Erdos396PrimePowerBlocks

open Finset

private theorem factorial_quotient {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p n.factorial = padicValNat p (n/p).factorial + n/p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← padicValNat_mul_div_factorial (p := p) n, padicValNat_factorial_mul]

/-- Separating a low base-p block splits the factorial valuation into
the high and low factorial valuations and a geometric-sum correction. -/
theorem factorial_block {p : ℕ} (hp : p.Prime) (e m r : ℕ) (hr : r < p^e) :
    padicValNat p (p^e*m+r).factorial =
      padicValNat p m.factorial + (∑ j ∈ range e, p^j)*m + padicValNat p r.factorial := by
  induction e generalizing r with
  | zero =>
      have hR : r = 0 := by simpa using hr
      simp [hR]
  | succ e ih =>
      have hSmall : r/p < p^e := (Nat.div_lt_iff_lt_mul hp.pos).2 (by simpa [pow_succ] using hr)
      have hQuot : (p^(e+1)*m+r)/p = p^e*m + r/p := by
        rw [pow_succ', mul_assoc, Nat.mul_add_div hp.pos]
      have hN := factorial_quotient hp (p^(e+1)*m+r)
      have hR := factorial_quotient hp r
      rw [hQuot, ih (r/p) hSmall] at hN
      rw [sum_range_succ, add_mul]
      omega

private theorem central_factorial_balance {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p n.centralBinom + 2 * padicValNat p n.factorial =
      padicValNat p (2*n).factorial := by
  have : Fact p.Prime := ⟨hp⟩
  have hNat : n.centralBinom*n.factorial*n.factorial = (2*n).factorial := by
    simpa only [Nat.centralBinom_eq_two_mul_choose, two_mul] using
      Nat.add_choose_mul_factorial_mul_factorial n n
  have h := congrArg (padicValNat p) hNat
  rw [padicValNat.mul (Nat.mul_ne_zero (Nat.centralBinom_ne_zero n) (Nat.factorial_ne_zero n))
    (Nat.factorial_ne_zero n),
    padicValNat.mul (Nat.centralBinom_ne_zero n) (Nat.factorial_ne_zero n)] at h
  omega

/-- The carry from a block of e digits affects the high block by exactly
the valuation of the odd integer 2*m+1. The boundary carry itself is
already counted in the low block's central binomial coefficient. -/
theorem central_binomial_block {p : ℕ} (hp : p.Prime) (e m r : ℕ) (hr : r < p^e) :
    (p^e*m+r).centralBinom.factorization p =
      m.centralBinom.factorization p + r.centralBinom.factorization p +
        if p^e ≤ 2*r then (2*m+1).factorization p else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [Nat.factorization_def _ hp]
  have hAll := central_factorial_balance hp (p^e*m+r)
  rw [factorial_block hp e m r hr] at hAll
  have hHigh := central_factorial_balance hp m
  have hLow := central_factorial_balance hp r
  by_cases hCarry : p^e ≤ 2*r
  · rw [if_pos hCarry]
    let tail := 2*r-p^e
    have hTail : tail < p^e := by dsimp [tail]; omega
    have hSplit : 2*(p^e*m+r) = p^e*(2*m+1)+tail := by
      rw [Nat.mul_add (p^e) (2*m) 1, mul_one]
      calc
        2*(p^e*m+r) = p^e*(2*m)+2*r := by ring
        _ = _ := by dsimp [tail]; omega
    have hRSplit : 2*r = p^e*1+tail := by simp [tail, Nat.add_sub_of_le hCarry]
    rw [hSplit, factorial_block hp e (2*m+1) tail hTail,
      Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero (2*m))] at hAll
    rw [hRSplit, factorial_block hp e 1 tail hTail,
      Nat.factorial_one, padicValNat_one_right, zero_add, mul_one] at hLow
    have hTwice : (∑ j ∈ range e, p^j)*(2*m+1) =
        2*((∑ j ∈ range e, p^j)*m)+(∑ j ∈ range e, p^j) := by ring
    rw [hTwice] at hAll
    omega
  · rw [if_neg hCarry]
    have hDouble : 2*r < p^e := Nat.lt_of_not_ge hCarry
    rw [show 2*(p^e*m+r) = p^e*(2*m)+2*r by ring,
      factorial_block hp e (2*m) (2*r) hDouble] at hAll
    have hTwice : (∑ j ∈ range e, p^j)*(2*m) = 2*((∑ j ∈ range e, p^j)*m) := by ring
    rw [hTwice] at hAll
    omega

/-- If the low digits contain the small offset i and no carry, all the
p-valuation comes from the cofactor after removing the entire block. -/
theorem central_binomial_small_offset {p e m i : ℕ} (hp : p.Prime) (he : 0 < e)
    (hi : 2*i < p) :
    (p^e*m+i).centralBinom.factorization p = m.centralBinom.factorization p := by
  have hPe : p ≤ p^e := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (show 1 ≤ e by omega)
  have hCarry : 2*i < p^e := hi.trans_le hPe
  rw [central_binomial_block hp e m i (by omega), if_neg (Nat.not_le_of_lt hCarry),
    Nat.factorization_centralBinom_eq_zero_of_two_mul_lt hi, add_zero, add_zero]

/-- For a prime power demanded by a small offset, the supply test can be
run on the smaller cofactor alone. The offset i may be zero. -/
theorem prime_power_cofactor_test {p e m i : ℕ} (hp : p.Prime) (he : 0 < e) (hi : 2*i < p) :
    p^e ∣ (p^e*m+i).centralBinom ↔ p^e ∣ m.centralBinom := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _),
    hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _),
    central_binomial_small_offset hp he hi]

/-- At offset i with 2*i<p, any demanded odd prime power P must satisfy
P(P+1) ≤ 2*(n-i) in a successful window. -/
theorem odd_prime_power_cutoff {p e i n w : ℕ} (hp : p.Prime) (hOdd : p ≠ 2)
    (he : 0 < e) (hi : i < w) (hw : w ≤ n) (hOffset : 2*i < p)
    (hPower : p^e ∣ n-i) (hGood : n.descFactorial w ∣ n.centralBinom) :
    p^(2*e) + p^e ≤ 2*(n-i) := by
  obtain ⟨m,hm⟩ := hPower
  have hmPos : 0 < m := by
    by_contra! hZero
    have hEq : m = 0 := by omega
    rw [hEq,mul_zero] at hm
    omega
  have hSplit : n = p^e*m+i := by omega
  have hTerm : n-i ∣ n.descFactorial w := by
    rw [Nat.descFactorial_eq_prod_range]
    exact dvd_prod_of_mem (fun j => n-j) (mem_range.mpr hi)
  have hSupply : p^e ∣ n.centralBinom := (show p^e ∣ n-i from ⟨m,hm⟩).trans (hTerm.trans hGood)
  rw [hSplit, prime_power_cofactor_test hp he hOffset] at hSupply
  have hDemand := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mp hSupply
  have hSized : p^e ≤ 2*m := by
    calc
      _ ≤ p^m.centralBinom.factorization p := Nat.pow_le_pow_right hp.pos hDemand
      _ ≤ _ := Nat.pow_factorization_choose_le (by omega : 0 < 2*m)
  have hParity : Odd (p^e) := (hp.odd_of_ne_two hOdd).pow
  obtain ⟨k,hParity⟩ := hParity
  have hStrict : p^e+1 ≤ 2*m := by omega
  calc
    p^(2*e) + p^e = p^e*(p^e+1) := by rw [two_mul,pow_add]; ring
    _ ≤ p^e*(2*m) := Nat.mul_le_mul_left _ hStrict
    _ = 2*(n-i) := by rw [hm]; ring

#print axioms factorial_block
#print axioms central_binomial_block
#print axioms prime_power_cofactor_test
#print axioms odd_prime_power_cutoff

/-- At twice the half-power endpoint p^e+1, every one of the e available
base-p positions carries. -/
theorem central_binomial_half_power {p e m : ℕ} (hp : p.Prime) (hOdd : p ≠ 2)
    (hHalf : 2*m = p^e+1) :
    m.centralBinom.factorization p = e := by
  have hP : 3 ≤ p := by have := hp.two_le; omega
  have hPower : 0 < p^e := pow_pos hp.pos _
  have hBig : m+m < p^(e+1) := by
    rw [pow_succ]
    have hThree := Nat.mul_le_mul_left (p^e) hP
    rw [Nat.mul_comm (p^e) 3] at hThree
    omega
  have hLog := (Nat.log_lt_iff_lt_pow hp.one_lt (show m+m ≠ 0 by omega)).2 hBig
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hLog]
  have hCarries :
      (Ico 1 (e+1)).filter (fun j => p^j ≤ m % p^j + m % p^j) = Ico 1 (e+1) := by
    apply filter_eq_self.mpr
    intro j hj
    obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
    have hje : j ≤ e := by omega
    have hPow : p^e = p^j * p^(e-j) := by rw [← pow_add, Nat.add_sub_of_le hje]
    have hBound : p ≤ p^j := by
      simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hj₁
    have hOddTop : Odd (p^(e-j)) := (hp.odd_of_ne_two hOdd).pow
    have hOddLow : Odd (p^j) := (hp.odd_of_ne_two hOdd).pow
    obtain ⟨q,hQ⟩ := hOddTop
    obtain ⟨r,hR⟩ := hOddLow
    have hSplit : m = p^j*q+(r+1) := by
      have heq := calc
        2*m = p^j*p^(e-j)+1 := by rw [hHalf,hPow]
        _ = 2*(p^j*q)+p^j+1 := by rw [hQ]; ring
      omega
    have hr : r+1 < p^j := by omega
    rw [hSplit, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    omega
  rw [hCarries,Nat.card_Ico]
  omega

/-- The cutoff is attained for the single prime-power constraint, with
exact demand and supply both equal to e at the chosen offset. -/
theorem prime_power_cutoff_attained_locally {p e i : ℕ} (hp : p.Prime) (hOdd : p ≠ 2)
    (he : 0 < e) (hi : 2*i < p) :
    ∃ n : ℕ, 2*(n-i) = p^(2*e)+p^e ∧
      (n-i).factorization p = e ∧ n.centralBinom.factorization p = e := by
  have hOddP : Odd (p^e) := (hp.odd_of_ne_two hOdd).pow
  obtain ⟨k,hOddK⟩ := hOddP
  let m := k+1
  let n := p^e*m+i
  have hm : 0 < m := by dsimp [m]; omega
  have hHalf : 2*m = p^e+1 := by dsimp [m]; omega
  have hSub : n-i = p^e*m := by simp [n]
  have hDiv : p ∣ p^e := dvd_pow_self p he.ne'
  have hM : ¬p ∣ m := by
    intro h
    have hD : p ∣ p^e+1 := hHalf ▸ h.mul_left 2
    exact hp.not_dvd_one ((Nat.dvd_add_right hDiv).mp hD)
  refine ⟨n, ?_, ?_, ?_⟩
  · rw [hSub, show 2*(p^e*m) = p^e*(2*m) by ring,
      hHalf, two_mul, pow_add]
    ring
  · rw [hSub, Nat.factorization_mul (pow_pos hp.pos _).ne' hm.ne',
      Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow,
      Finsupp.coe_smul, Pi.smul_apply, hp.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd hM]
    simp
  · rw [show n = p^e*m+i by rfl, central_binomial_small_offset hp he hi]
    exact central_binomial_half_power hp hOdd hHalf

#print axioms central_binomial_half_power
#print axioms prime_power_cutoff_attained_locally

end Erdos396PrimePowerBlocks
