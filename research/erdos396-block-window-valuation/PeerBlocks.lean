import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

-- Original Lean by @ashish1909, desk notes 383399, 383403 and 383974.
/-! Exact central-binomial valuations on a prime-power block for Erdős 396. -/

namespace Erdos396PrimePowerBlocks

open Nat

private theorem factorial_digit {p : ℕ} [Fact p.Prime] (u r : ℕ) (hr : r < p) :
    padicValNat p (p*u+r).factorial = padicValNat p u.factorial + u := by
  rw [padicValNat_factorial_mul_add u hr, padicValNat_factorial_mul]

theorem factorial_block {p : ℕ} [hp : Fact p.Prime] (e u r : ℕ) (hr : r < p^e) :
    padicValNat p (p^e*u+r).factorial =
      u * padicValNat p (p^e).factorial + padicValNat p u.factorial + padicValNat p r.factorial := by
  induction e generalizing r with
  | zero =>
    have hz : r = 0 := by simpa using hr
    simp [hz]
  | succ e ih =>
    have hrq : r / p < p^e := (Nat.div_lt_iff_lt_mul hp.out.pos).mpr (by simpa [pow_succ] using hr)
    have hmod := Nat.mod_lt r hp.out.pos
    have he : p^(e+1)*u+r = p*(p^e*u+r/p)+r%p := by
      rw [pow_succ']; have hh := Nat.div_add_mod r p; nlinarith
    have hr' := factorial_digit (p := p) (r/p) (r%p) hmod
    rw [Nat.div_add_mod] at hr'
    have hpow := padicValNat_factorial_mul (p := p) (p^e)
    rw [← pow_succ'] at hpow
    rw [he, factorial_digit _ _ hmod, ih _ hrq, hpow, hr']
    ring

theorem central_factorial {p : ℕ} [Fact p.Prime] (n : ℕ) :
    padicValNat p (2*n).factorial = 2 * padicValNat p n.factorial + padicValNat p n.centralBinom := by
  have hh := Nat.add_choose_mul_factorial_mul_factorial n n
  change (n+n).choose n * n.factorial * n.factorial = (n+n).factorial at hh
  rw [← two_mul, ← Nat.centralBinom_eq_two_mul_choose] at hh
  rw [← hh, padicValNat.mul (Nat.mul_ne_zero (Nat.centralBinom_ne_zero _) (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    padicValNat.mul (Nat.centralBinom_ne_zero _) (Nat.factorial_ne_zero _)]
  omega

/-- In a base-p decomposition into a quotient and an e-digit remainder, the
only interaction in the central-binomial valuation is the carry into the
quotient. A crossing contributes the full valuation of 2*u+1. -/
theorem central_binom_block {p : ℕ} (hp : p.Prime) (e u r : ℕ) (hr : r < p^e) :
    padicValNat p (p^e*u+r).centralBinom =
      padicValNat p u.centralBinom + padicValNat p r.centralBinom +
      (if p^e ≤ 2*r then padicValNat p (2*u+1) else 0) := by
  let : Fact p.Prime := ⟨hp⟩
  have hu := central_factorial (p := p) u
  have hl := central_factorial (p := p) r
  have hn := central_factorial (p := p) (p^e*u+r)
  rw [factorial_block _ _ _ hr] at hn
  by_cases hc : p^e ≤ 2*r
  · let t := 2*r-p^e
    have ht : t < p^e := by dsimp [t]; omega
    have he : 2*r = p^e*1+t := by dsimp [t]; omega
    have h2 : 2*(p^e*u+r) = p^e*(2*u+1)+t := by rw [mul_add,he]; ring
    rw [h2, factorial_block _ _ _ ht] at hn
    rw [he, factorial_block _ _ _ ht] at hl
    have hs : padicValNat p (2*u+1).factorial =
        padicValNat p (2*u+1) + padicValNat p (2*u).factorial := by
      rw [Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
    rw [hs, add_mul, one_mul, mul_assoc] at hn
    simp only [one_mul, Nat.factorial_one, padicValNat_one_right, add_zero] at hl
    rw [if_pos hc]
    omega
  · have ht := lt_of_not_ge hc
    rw [show 2*(p^e*u+r)=p^e*(2*u)+2*r by ring, factorial_block _ _ _ ht, mul_assoc] at hn
    rw [if_neg hc]
    omega

/-- Exact demand test at the row p^e*u when the endpoint is r places later. -/
theorem row_power_test {p : ℕ} (hp : p.Prime) (e u r : ℕ) (hr : r < p^e) :
    (p^e ∣ (p^e*u+r).centralBinom) ↔
      e ≤ padicValNat p u.centralBinom + padicValNat p r.centralBinom +
        (if p^e ≤ 2*r then padicValNat p (2*u+1) else 0) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [padicValNat_dvd_iff_le (Nat.centralBinom_ne_zero _), central_binom_block hp e u r hr]

/-- The first offset paying the full row power is the midpoint whenever the
upper quotient contributes no carry. The successful endpoint itself works
for every quotient. -/
theorem first_paid_offset {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {e : ℕ}
    (he : 0 < e) (u : ℕ) (hu : ¬ p ∣ u.centralBinom) :
    let P := p^e
    let h := (P+1)/2
    (P ∣ (P*u+h).centralBinom) ∧ ∀ r < h, ¬P ∣ (P*u+r).centralBinom := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨s, hs⟩ := (hp.odd_of_ne_two hp2).pow (n := e)
  have hP : p^e = 2*s+1 := by omega
  have hdiv : p ∣ p^e := dvd_pow_self p (by omega)
  have hPgt : 1 < p^e := Nat.one_lt_pow (by omega) hp.one_lt
  have hh : (p^e+1)/2 = s+1 := by omega
  dsimp only
  rw [hh]
  constructor
  · let t := p^e*u+s
    have hn : 2*t+1 = p^e*(2*u+1) := by dsimp [t]; nlinarith [hP]
    have hnp : ¬ p ∣ t+1 := by
      intro hd
      have h1 : p ∣ 2*t+1 := hn ▸ hdiv.trans (dvd_mul_right _ _)
      have h2 : p ∣ 2*(t+1) := dvd_mul_of_dvd_right hd _
      rw [show 2*(t+1)=(2*t+1)+1 by ring] at h2
      exact hp.not_dvd_one ((Nat.dvd_add_iff_right h1).mpr h2)
    have hcop : (p^e).Coprime (t+1) := (hp.coprime_iff_not_dvd.mpr hnp).pow_left e
    have hterm : p^e ∣ 2*t+1 := hn ▸ dvd_mul_right _ _
    have hd : p^e ∣ (t+1)*(t+1).centralBinom := by
      rw [Nat.succ_mul_centralBinom_succ]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hterm 2) _
    change p^e ∣ (p^e*u+(s+1)).centralBinom
    rw [← Nat.add_assoc]
    exact hcop.dvd_of_dvd_mul_left hd
  · intro r hr hd
    have hlow : 2*r < p^e := by omega
    have hh := (row_power_test hp e u r (by omega)).mp hd
    rw [if_neg (by omega), padicValNat.eq_zero_of_not_dvd hu, zero_add, add_zero] at hh
    by_cases hz : r = 0
    · subst r
      simp at hh
      omega
    · have hf := Nat.pow_factorization_choose_le (p := p) (k := r) (n := 2*r) (by omega)
      rw [← Nat.centralBinom_eq_two_mul_choose, Nat.factorization_def _ hp] at hf
      have hb := (Nat.pow_le_pow_right hp.pos hh).trans hf
      omega

/-- A descending window that contains the row p^e*u fails the Erdős
divisibility test before the first payable offset. -/
theorem window_obstruction {p e u r k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 0 < e) (hu : ¬p ∣ u.centralBinom) (hr : r < (p^e+1)/2) (hk : r ≤ k) :
    let n := p^e*u+r
    ¬n.descFactorial (k+1) ∣ n.centralBinom := by
  let n := p^e*u+r
  change ¬n.descFactorial (k+1) ∣ n.centralBinom
  intro hw
  have hrow : n-r ∣ n.descFactorial (k+1) := by
    rw [Nat.descFactorial_eq_prod_range]
    exact Finset.dvd_prod_of_mem (fun j : ℕ => n-j) (Finset.mem_range.mpr (by omega : r<k+1))
  have hbase : p^e ∣ n-r := by
    dsimp [n]
    rw [Nat.add_sub_cancel]
    exact dvd_mul_right _ _
  exact (first_paid_offset hp hp2 he u hu).2 r hr (hbase.trans (hrow.trans hw))

end Erdos396PrimePowerBlocks

#print axioms Erdos396PrimePowerBlocks.factorial_block
#print axioms Erdos396PrimePowerBlocks.central_binom_block
#print axioms Erdos396PrimePowerBlocks.row_power_test
#print axioms Erdos396PrimePowerBlocks.first_paid_offset
#print axioms Erdos396PrimePowerBlocks.window_obstruction
#print axioms Erdos396PrimePowerBlocks.central_factorial
