import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic

/-! Signed integer coefficients of absolute value below the base are
uniquely detected when a polynomial is evaluated at that base. -/

namespace Erdos101ProjectionPolynomial

open Polynomial

/-- A bounded signed-digit polynomial vanishing at the radix is zero. -/
theorem integer_eval_zero {f : ℤ[X]} {base : ℕ} (bp : 0 < base)
    (digits : ∀ i, (f.coeff i).natAbs < base) (zero : f.eval (base:ℤ)=0) : f=0 := by
  have strong : ∀ d : ℕ, ∀ g : ℤ[X], g.natDegree ≤ d →
      (∀ i, (g.coeff i).natAbs < base) → g.eval (base:ℤ)=0 → g=0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d smaller =>
      intro g degree bounded evaluates
      have decomp := congrArg (fun p : ℤ[X] => p.eval (base:ℤ)) (Polynomial.X_mul_divX_add g)
      simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
        evaluates] at decomp
      have div : (base:ℤ) ∣ g.coeff 0 := ⟨-(g.divX.eval (base:ℤ)), by linear_combination decomp⟩
      obtain ⟨t,eq⟩ := div
      have natdiv : base ∣ (g.coeff 0).natAbs := by
        rw [eq,Int.natAbs_mul]
        simp
      have c0 : g.coeff 0=0 :=
        Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt natdiv (bounded 0))
      by_cases at_zero : g.natDegree=0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero at_zero,c0,Polynomial.C_0]
      have shifted_degree : g.divX.natDegree < d := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
        omega
      have shifted : g.divX.eval (base:ℤ)=0 := by
        rw [c0,add_zero] at decomp
        exact (mul_eq_zero.mp decomp).resolve_left (by exact_mod_cast bp.ne')
      have shifted_zero := smaller g.divX.natDegree shifted_degree g.divX le_rfl
        (fun i => by rw [Polynomial.coeff_divX]; exact bounded (i+1)) shifted
      rw [←Polynomial.X_mul_divX_add g,shifted_zero,c0,mul_zero,Polynomial.C_0,add_zero]
  exact strong f.natDegree f le_rfl digits zero

end Erdos101ProjectionPolynomial

#print axioms Erdos101ProjectionPolynomial.integer_eval_zero
