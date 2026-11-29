import BranchSupport
import UnitaryGap

/-! The forced simple coefficients leave a small reciprocal budget. -/

namespace Erdos1052WindowSupport

open Finset Erdos1052WindowResidue Erdos1052NonFermat

private theorem sum_le_product {T : Finset ℕ} (f : ℕ → ℚ) (nonneg : ∀ p∈T, 0≤f p) :
    1+(∑ p∈T, f p) ≤ ∏ p∈T, (1+f p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T notMem ih =>
    rw [sum_insert notMem,prod_insert notMem]
    have first := nonneg p (mem_insert_self _ _)
    have rest : ∀ q∈T, 0≤f q := fun q hq => nonneg q (mem_insert_of_mem hq)
    have hTotal : 0 ≤ ∑ q∈T, f q := Finset.sum_nonneg rest
    have multiply := mul_le_mul_of_nonneg_left (ih rest) (by linarith : 0 ≤ 1+f p)
    have cross := mul_nonneg first hTotal
    nlinarith

theorem mandatory_mass {n : ℕ} (simple : ∀ p∈mandatorySimplePrimes, n.factorization p=1) :
    mass mandatorySimplePrimes n.factorization = (2147483648/1073818813 : ℚ) := by
  unfold mass
  rw [show (∏ p∈mandatorySimplePrimes, (1+1/(p:ℚ)^n.factorization p)) =
      ∏ p∈mandatorySimplePrimes, (1+1/(p:ℚ)) from
    Finset.prod_congr rfl (fun p hp => by rw [simple p hp,pow_one])]
  decide +kernel

theorem reciprocal_budget {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (known : mandatorySimplePrimes ⊆ n.primeFactors)
    (simple : ∀ p∈mandatorySimplePrimes, n.factorization p=1)
    (T : Finset ℕ) (sub : T ⊆ n.primeFactors) (separate : Disjoint mandatorySimplePrimes T) :
    (∑ p∈T, 1/(p:ℚ)^n.factorization p) ≤ (76989/1073741824 : ℚ) := by
  let f := fun p : ℕ => 1/(p:ℚ)^n.factorization p
  have mass_upper : mass (mandatorySimplePrimes ∪ T) n.factorization ≤ 2 := by
    rw [←unitary_mass perfect]
    unfold mass
    apply prod_le_prod_of_subset_of_one_le (union_subset known sub)
    · intro p _
      positivity
    · intro p _ _
      exact le_add_of_nonneg_right (by positivity)
  have h : mass mandatorySimplePrimes n.factorization * mass T n.factorization ≤ 2 := by
    unfold mass
    rw [← prod_union separate]
    exact mass_upper
  rw [mandatory_mass simple] at h
  have lower := sum_le_product (T:=T) f (fun _ _ => by dsimp [f]; positivity)
  change 1+(∑ p∈T, f p) ≤ mass T n.factorization at lower
  change (∑ p∈T, f p) ≤ _
  linarith

theorem extra_primepower_lower {n p : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (known : mandatorySimplePrimes ⊆ n.primeFactors)
    (simple : ∀ p∈mandatorySimplePrimes, n.factorization p=1)
    (hp : p∈n.primeFactors) (outside : p∉mandatorySimplePrimes) :
    13947 ≤ p^n.factorization p := by
  have distinct : Disjoint mandatorySimplePrimes ({p}:Finset ℕ) := by
    simpa [disjoint_singleton_right] using outside
  have h := reciprocal_budget perfect known simple {p} (singleton_subset_iff.mpr hp) distinct
  rw [sum_singleton] at h
  by_contra! small
  have positive : 0 < (p:ℚ)^n.factorization p := by
    have ppos : 0 < (p:ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    positivity
  have capped : (p:ℚ)^n.factorization p ≤ 13946 := by
    exact_mod_cast (show p^n.factorization p ≤ 13946 by omega)
  have reverse := one_div_le_one_div_of_le positive capped
  linarith

theorem extra_small_simple_count {n M : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (known : mandatorySimplePrimes ⊆ n.primeFactors)
    (simple : ∀ p∈mandatorySimplePrimes, n.factorization p=1)
    (T : Finset ℕ) (sub : T ⊆ n.primeFactors) (separate : Disjoint mandatorySimplePrimes T)
    (M0 : 0<M) (small : ∀ p∈T, n.factorization p=1 ∧ p≤M) :
    1073741824*T.card ≤ 76989*M := by
  have budget := reciprocal_budget perfect known simple T sub separate
  have each (p : ℕ) (hp : p∈T) : 1/(M:ℚ) ≤ 1/(p:ℚ)^n.factorization p := by
    obtain ⟨one,le⟩ := small p hp
    have pos : 0 < (p:ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors (sub hp)).pos
    rw [one,pow_one]
    exact one_div_le_one_div_of_le pos (by exact_mod_cast le)
  have sum := (Finset.sum_le_sum each).trans budget
  rw [Finset.sum_const,nsmul_eq_mul,one_div,←div_eq_mul_inv] at sum
  have pos : 0 < (M:ℚ) := by exact_mod_cast M0
  have scaled := (div_le_iff₀ pos).mp sum
  have result : (1073741824:ℚ)*T.card ≤ 76989*(M:ℚ) := by linarith
  exact_mod_cast result

end Erdos1052WindowSupport

#print axioms Erdos1052WindowSupport.mandatory_mass
#print axioms Erdos1052WindowSupport.reciprocal_budget
#print axioms Erdos1052WindowSupport.extra_primepower_lower
#print axioms Erdos1052WindowSupport.extra_small_simple_count
