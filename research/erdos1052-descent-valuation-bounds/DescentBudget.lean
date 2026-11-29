import DescentSupport

/-! Separate the binary budget, repeated-prime budget and bounded tail
along largest-prime descents. -/

namespace Erdos1052Descent

open Relation Finset

theorem simple_binary_budget {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (simple : Simple n p) : (p+1).factorization 2 ≤ n.factorization 2+1 := by
  have component : 1+p^n.factorization p ∣ 
      ∏ x ∈ n.primeFactors, (1+x^n.factorization x) := Finset.dvd_prod_of_mem _ simple.1
  rw [simple.2.2,pow_one,add_comm 1 p,OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at component
  have power := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr le_rfl
  have bound := (Nat.prime_two.pow_dvd_iff_le_factorization
    (Nat.mul_ne_zero (by decide) hn.2.ne')).mp (power.trans component)
  rw [Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne',Finsupp.add_apply,
    Nat.prime_two.factorization_self,add_comm 1] at bound
  exact bound

/-- The value needed if a descent node is still in the simple support. -/
def supportBudget (n : ℕ) (S : Finset ℕ) (q : ℕ) : ℕ :=
  if q=2 then n.factorization 2+1 else if q ∈ S then n.factorization q else 1

theorem complete_descent_budget {n s p q M : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : RepeatedSpec n S) (simple : Simple n s) (walk : ReflTransGen Down s p)
    (cap : ∀ z ∈ S, z ≤ M) (qp : q.Prime) :
    (p+1).factorization q ≤ max (Nat.log q (M+1)) (max 1 (supportBudget n S q)) := by
  rcases chain_provenance hn spec simple walk with rfl|hp|⟨z,hz,_,zToP⟩
  · exact (terminal_valuation_le_one q qp).trans ((le_max_left _ _).trans (le_max_right _ _))
  · apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _))
    unfold supportBudget
    by_cases q2 : q=2
    · subst q
      simpa using simple_binary_budget hn hp
    rw [if_neg q2]
    by_cases mem : q ∈ S
    · rw [if_pos mem]
      exact successor_valuation_le hn hp qp q2
    · rw [if_neg mem]
      apply (successor_valuation_le hn hp qp q2).trans
      by_contra! high
      exact mem ((spec q).mpr ⟨qp,q2,(qp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  · apply le_trans _ (le_max_left _ _)
    exact successor_log_bound qp ((down_chain_le zToP).trans (cap z hz))

/-- Uniformity off the repeated prime on the singleton branch, with a bound
that is independent of the source prime, greatest factor, and cofactor rise. -/
theorem singleton_uniform_bound {t q : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (qt : q ≠ t) :
    ∃ E : ℕ, ∀ p : ℕ,
      (∃ n s : ℕ, Erdos1052.IsUnitaryPerfect n ∧ RepeatedSpec n {t} ∧
        Simple n s ∧ ReflTransGen Down s p) → (p+1).factorization q ≤ E := by
  refine ⟨max 1 (Nat.log q (t+1)),?_⟩
  rintro p ⟨n,s,hn,spec,start,walk⟩
  by_cases val : 2 ≤ (p+1).factorization q
  · exact (singleton_valuation hn spec start walk qp q2 qt val).trans (le_max_right _ _)
  · exact (show (p+1).factorization q ≤ 1 by omega).trans (le_max_left _ _)

end Erdos1052Descent

#print axioms Erdos1052Descent.simple_binary_budget
#print axioms Erdos1052Descent.complete_descent_budget
#print axioms Erdos1052Descent.singleton_uniform_bound
