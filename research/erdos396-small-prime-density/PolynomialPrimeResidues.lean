import QuadraticPrimeDensity
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Inductions

/-! A unit linear term gives invertibility in every prime-power residue ring. -/

namespace Erdos396PolynomialPrimeDensity

open Polynomial Erdos396SmallPrimeDensity Erdos396QuadraticPrimeDensity

private theorem eval_modEq (f : Polynomial ℕ) {m x y : ℕ} (h : x ≡ y [MOD m]) :
    f.eval x ≡ f.eval y [MOD m] := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb => simpa only [eval_add] using ha.add hb
  | monomial n a => simpa only [eval_monomial] using (h.pow n).mul_left a

private def unitSequence (p b : ℕ) (F : ℕ → ℕ) (t : ℕ) : ℕ := p*F t+b*t

private theorem unit_sequence_recovers {p : ℕ} (hp : p.Prime) (b : ℕ) (hB : ¬p ∣ b)
    (F : ℕ → ℕ) (hF : ∀ m {x y}, x ≡ y [MOD m] → F x ≡ F y [MOD m]) (k : ℕ) :
    ∀ {x y}, unitSequence p b F x ≡ unitSequence p b F y [MOD p^k] →
      x ≡ y [MOD p^k] := by
  induction k with
  | zero => intro x y _; simp [Nat.ModEq,Nat.mod_one]
  | succ k ih =>
    intro x y he
    have he' : unitSequence p b F x ≡ unitSequence p b F y [MOD p*p^k] := by
      simpa only [pow_succ'] using he
    have hOld := ih (Nat.ModEq.of_mul_left p he')
    have hRest := (hF (p^k) hOld).mul_left' p
    have hLinear : b*x ≡ b*y [MOD p^(k+1)] := by
      rw [pow_succ']
      exact hRest.add_left_cancel he'
    exact Nat.ModEq.cancel_left_of_coprime
      (hp.coprime_pow_of_not_dvd hB).symm.gcd_eq_one hLinear

/-- The number of preimages of a residue is bounded by the fixed scale
when the normalized map consists of a unit linear term and a term
divisible by p that preserves congruence after division by p. -/
theorem scaled_unit_sequence_periodic_fibers {p : ℕ} (hp : p.Prime)
    (s b c : ℕ) (hB : ¬ p ∣ b) (F : ℕ → ℕ)
    (hF : ∀ m {x y}, x ≡ y [MOD m] → F x ≡ F y [MOD m]) :
    PeriodicFiberBound p (fun t => c+p^s*(p*F t+b*t)) (p^s) := by
  apply periodic_fiber_of_modEq hp _ s
  · intro k x y he
    exact ((((hF _ he).mul_left p).add (he.mul_left b)).mul_left (p^s)).add_left c
  · intro k x y he
    by_cases hs : s ≤ k
    · have hPow : p^s*p^(k-s) = p^k := by rw [←pow_add,Nat.add_sub_of_le hs]
      have hScale : p^s*unitSequence p b F x ≡ p^s*unitSequence p b F y [MOD p^s*p^(k-s)] :=
        Nat.ModEq.add_left_cancel' c (hPow ▸ he)
      exact unit_sequence_recovers hp b hB F hF (k-s)
        (Nat.ModEq.mul_left_cancel' (pow_ne_zero _ hp.ne_zero) hScale)
    · rw [Nat.sub_eq_zero_of_le (by omega : k ≤ s),pow_zero]
      simp [Nat.ModEq,Nat.mod_one]

private theorem taylor_split_two (P : Polynomial ℕ) (a t : ℕ) :
    P.eval (a+t) = P.eval a + P.derivative.eval a*t +
      t^2 * ((P.taylor a).divX.divX).eval t := by
  let G := P.taylor a
  have h0 : G.coeff 0 = P.eval a := by simp [G]
  have h1 : G.divX.coeff 0 = P.derivative.eval a := by simp [G,coeff_divX]
  have he : G.eval t = P.eval (a+t) := by
    simp [G,taylor_apply,eval_comp,Nat.add_comm]
  have ha := congrArg (fun g : Polynomial ℕ => g.eval t) (X_mul_divX_add G)
  have hb := congrArg (fun g : Polynomial ℕ => g.eval t) (X_mul_divX_add G.divX)
  simp only [eval_add,eval_mul,eval_X,eval_C] at ha hb
  rw [←he,←ha,←hb,h0,h1]
  ring

/-- On an input class where the derivative is nonzero modulo p^k,
the output sequence has fibers bounded uniformly in the output precision. -/
theorem polynomial_good_class_fibers {p : ℕ} (hp : p.Prime) (P : Polynomial ℕ) (r k : ℕ)
    (hGood : ¬ p^k ∣ P.derivative.eval r) :
    ∃ D, PeriodicFiberBound p (fun t => P.eval (r+p^k*t)) D := by
  have hN : P.derivative.eval r ≠ 0 := fun h => hGood (h ▸ dvd_zero _)
  obtain ⟨e,b,hB,hDer⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN p hp.ne_one
  have he : e < k := by
    by_contra! h
    exact hGood (hDer.symm ▸ (Nat.pow_dvd_pow p h).trans (dvd_mul_right _ _))
  let Q := (P.taylor r).divX.divX
  let F (t : ℕ) := p^(k-e-1)*t^2*Q.eval (p^k*t)
  have hF (m : ℕ) {x y : ℕ} (h : x ≡ y [MOD m]) : F x ≡ F y [MOD m] :=
    ((h.pow 2).mul_left _).mul (eval_modEq Q (h.mul_left _))
  have hPow : p^(k+e)*p*p^(k-e-1) = (p^k)^2 := by
    rw [←pow_succ,←pow_add,show k+e+1+(k-e-1)=k+k by omega,pow_add,pow_two]
  have hForm : (fun t => P.eval (r+p^k*t)) =
      fun t => P.eval r+p^(k+e)*(p*F t+b*t) := by
    funext t
    calc
      P.eval (r+p^k*t) =
          P.eval r+(p^e*b)*(p^k*t)+(p^k*t)^2 * Q.eval (p^k*t) := by
            rw [taylor_split_two,hDer]
      _ = P.eval r+(p^(k+e)*b)*t+((p^k)^2)*(t^2*Q.eval (p^k*t)) := by
            rw [pow_add]
            ring
      _ = _ := by rw [←hPow]; unfold F; ring
  rw [hForm]
  exact ⟨p^(k+e),scaled_unit_sequence_periodic_fibers hp _ _ _ hB F hF⟩

#print axioms polynomial_good_class_fibers


/-- Dividing the output by p on an input class with a unit derivative
gives a permutation at every higher power of p. -/
theorem polynomial_quotient_fibers_of_unit_derivative {p : ℕ} (hp : p.Prime)
    (P : Polynomial ℕ) (r : ℕ) (hUnit : ¬p ∣ P.derivative.eval r) :
    PeriodicFiberBound p (fun t => P.eval (r+p*t)/p) 1 := by
  let Q := (P.taylor r).divX.divX
  let F (t : ℕ) := t^2*Q.eval (p*t)
  have hF (m : ℕ) {x y : ℕ} (h : x ≡ y [MOD m]) : F x ≡ F y [MOD m] :=
    (h.pow 2).mul (eval_modEq Q (h.mul_left p))
  have hForm : (fun t => P.eval (r+p*t)/p) =
      fun t => P.eval r/p+(p*F t+P.derivative.eval r*t) := by
    funext t
    have hTaylor : P.eval (r+p*t) =
        P.eval r+p*(p*F t+P.derivative.eval r*t) := by
      rw [taylor_split_two]
      unfold F Q
      ring
    rw [hTaylor,Nat.add_mul_div_left _ _ hp.pos]
  rw [hForm]
  simpa only [pow_zero,one_mul] using
    scaled_unit_sequence_periodic_fibers hp 0 _ _ hUnit F hF

theorem polynomial_eval_residue (P : Polynomial ℕ) (p t : ℕ) :
    (P.eval (t%p))%p = (P.eval t)%p :=
  eval_modEq P (by simp [Nat.ModEq])

#print axioms polynomial_quotient_fibers_of_unit_derivative

end Erdos396PolynomialPrimeDensity
