import PrefixEnvelope
import Mathlib.Data.Nat.Prime.Factorial

/-! The two shorter ranges of widths for an odd prime. -/

namespace Erdos396PrimeEnvelope

open Finset Erdos396PowerShift Erdos396Witness

theorem factorial_window_lower {p k n : ℕ} (kn : k ≤ n) :
    k.factorial.factorization p ≤ (n.descFactorial k).factorization p := by
  have nz : n.descFactorial k ≠ 0 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.choose_pos kn).ne'
  exact Nat.factorization_le_factorization_of_dvd_right
    (Nat.factorial_dvd_descFactorial n k) (Nat.factorial_ne_zero _) nz

private theorem mid_remainder {p n : ℕ} (lo : p ≤ n) (hi : n < 2*p) :
    n%p = n-p := by
  rw [Nat.mod_eq_sub_mod lo,Nat.mod_eq_of_lt (show n-p<p by omega)]

private theorem factorial_at_mid {p k : ℕ} (prime : p.Prime) (p3 : 3 ≤ p)
    (lo : p ≤ k) (hi : k<2*p) : k.factorial.factorization p=1 := by
  have p3sq : p*3 ≤ p^2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ p3
  have short : k<p^2 := hi.trans_le ((by omega : 2*p ≤ p*3).trans p3sq)
  have lp := (Nat.log_lt_iff_lt_pow prime.one_lt (show k ≠ 0 by omega)).mpr short
  have dlo : 1 ≤ k/p := (Nat.le_div_iff_mul_le prime.pos).mpr (by simpa using lo)
  have dhi : k/p<2 := (Nat.div_lt_iff_lt_mul prime.pos).mpr hi
  have d : k/p=1 := by omega
  rw [Nat.factorization_factorial prime lp,
    show (Ico 1 2 : Finset ℕ)={1} by decide,Finset.sum_singleton,pow_one,d]

theorem first_odd_window_below_prime {p k : ℕ} (prime : p.Prime) (short : k < p) :
    (k.descFactorial k).factorization p ≤ k.centralBinom.factorization p := by
  have hz : k.factorial.factorization p=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun d => (not_le_of_gt short) (prime.dvd_factorial.mp d))
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.choose_self,mul_one,hz]
  exact Nat.zero_le _

theorem first_odd_window_middle {p k : ℕ} (prime : p.Prime) (odd : p ≠ 2)
    (low : p ≤ k) (high : k<2*p) :
    let t := max k (p+(p+1)/2)
    k ≤ t ∧ (t.descFactorial k).factorization p ≤ t.centralBinom.factorization p ∧
      ∀ n, k ≤ n → (n.descFactorial k).factorization p ≤ n.centralBinom.factorization p → t ≤ n := by
  let half := (p+1)/2
  let t := max k (p+half)
  have p3 : 3 ≤ p := by have := prime.two_le; omega
  have parity := Nat.odd_iff.mp (prime.odd_of_ne_two odd)
  have twice : half+half=p+1 := by unfold half; omega
  have p3sq : p*3 ≤ p^2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ p3
  have span : 2*p ≤ p^2 := (by omega : 2*p ≤ p*3).trans p3sq
  have tl : p ≤ t := low.trans (le_max_left _ _)
  have tr : t<2*p := max_lt high (by omega)
  have kl : k ≤ t := le_max_left _ _
  have tshort : t<p^2 := tr.trans_le span
  have kshort : k<p^2 := kl.trans_lt tshort
  have unit : (t.choose k).factorization p=0 := by
    apply (choose_unit_iff prime tshort kl).mpr
    intro i ip im
    have options : i=1 ∨ i=2 := by omega
    rcases options with rfl | rfl
    · rw [pow_one,mid_remainder low high,mid_remainder tl tr]
      exact Nat.sub_le_sub_right kl p
    · rw [Nat.mod_eq_of_lt kshort,Nat.mod_eq_of_lt tshort]
      exact kl
  have cf : 1 ≤ t.centralBinom.factorization p := by
    have f : 4 ≤ p^2 := by rw [pow_two]; nlinarith
    have scaled : 4*p ≤ p^3 := by
      rw [pow_succ,mul_comm 4]
      rw [mul_comm (p^2) p]
      exact Nat.mul_le_mul_left _ f
    have lt : t+t<p^3 := (by omega : t+t<4*p).trans_le scaled
    rw [central_valuation prime lt]
    apply Finset.card_pos.mpr
    refine ⟨1,Finset.mem_filter.mpr ⟨by decide,?_⟩⟩
    have marked : p+half ≤ t := le_max_right _ _
    rw [pow_one,mid_remainder tl tr]
    omega
  have fm := factorial_at_mid prime p3 low high
  change k ≤ t ∧ _ ∧ _
  refine ⟨kl,?_,?_⟩
  · rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos kl).ne',
      Finsupp.add_apply,fm,unit,add_zero]
    exact cf
  · intro n kn paid
    by_contra! early
    have cut : n<p+half := by
      by_contra! other
      exact early.not_ge (max_le kn other)
    have nl := low.trans kn
    have nr : n<2*p := by omega
    have no : n % p + n % p < p := by
      rw [mid_remainder nl nr]
      omega
    have nhead : n+n < p^2 := (by omega : n+n < p*3).trans_le p3sq
    have empty : n.centralBinom.factorization p=0 := by
      rw [central_valuation prime nhead]
      unfold carryCount
      simpa [show (Ico 1 2 : Finset ℕ) = {1} by decide] using no
    have demand := factorial_window_lower (p:=p) kn
    omega

/-- For width at least twice an odd prime, the factorial valuation gives
enough digits for the exact minimum formula. -/
theorem wide_odd_window_fits {p k : ℕ} (prime : p.Prime) (odd : p ≠ 2) (wide : 2*p ≤ k) :
    k<p^k.factorial.factorization p := by
  let d := k/p
  have p3 : 3 ≤ p := by have := prime.two_le; omega
  have d2 : 2 ≤ d := (Nat.le_div_iff_mul_le prime.pos).mpr wide
  have mod := Nat.mod_add_div k p
  have rem := Nat.mod_lt k prime.pos
  have bound : p*d ≤ k := by unfold d; omega
  have val := Nat.factorization_le_factorization_of_dvd_right (a:=p)
    (Nat.factorial_dvd_factorial bound) (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  rw [Nat.factorization_factorial_mul prime] at val
  have exp : d ≤ k.factorial.factorization p := by omega
  have power_bound (j : ℕ) (large : 2 ≤ j) : p*(j+1) ≤ p^j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases above : 2 ≤ j
      · have h := Nat.mul_le_mul_right p (ih above)
        have scale : (j+1)+1 ≤ (j+1)*p := by
          have cp := Nat.mul_le_mul_left (j+1) prime.two_le
          omega
        have h' := Nat.mul_le_mul_left p scale
        rw [show p*((j+1)*p)=(p*(j+1))*p by ring] at h'
        rw [pow_succ]
        exact h'.trans h
      · have j1 : j=1 := by omega
        subst j
        change p*3 ≤ p^2
        rw [pow_two]
        exact Nat.mul_le_mul_left _ p3
  have small : k<p*(d+1) := by
    rw [Nat.mul_succ]
    unfold d
    omega
  exact small.trans_le ((power_bound d d2).trans (Nat.pow_le_pow_right prime.pos exp))

end Erdos396PrimeEnvelope

#print axioms Erdos396PrimeEnvelope.first_odd_window_below_prime
#print axioms Erdos396PrimeEnvelope.first_odd_window_middle
#print axioms Erdos396PrimeEnvelope.wide_odd_window_fits
