import ProjectionPolynomial
import Mathlib.Algebra.Polynomial.Roots

/-! A single evaluation point gives an injective planar projection
that preserves collinearity for an entire finite family. -/

namespace Erdos101ProjectionPolynomial

open Polynomial Finset

variable {K : Type*} [Field K]

theorem weighted_sub (f g : K[X]) :
    weightedDerivative (f-g)=weightedDerivative f-weightedDerivative g := by
  simp [weightedDerivative,Polynomial.derivative_sub,mul_sub]

variable [CharZero K]

private theorem avoid_roots (family : Finset K[X]) :
    ∃ b : K, ∀ f ∈ family, f≠0 → f.eval b≠0 := by
  classical
  have infiniteField : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
  let forbidden := family.biUnion (fun f => f.roots.toFinset)
  obtain ⟨b,absent⟩ := Infinite.exists_notMem_finset forbidden
  refine ⟨b,fun f hf nonzero root => absent (Finset.mem_biUnion.mpr ⟨f,hf,?_⟩)⟩
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nonzero).mpr root)

theorem determinant_zero_iff {f g : K[X]} (fn : f≠0) :
    determinant f g=0 ↔ ∃ a : K, g=C a*f := by
  constructor
  · intro zero
    by_contra! h
    exact determinant_ne_zero fn h zero
  · rintro ⟨a,rfl⟩
    simp only [determinant,weightedDerivative,Polynomial.derivative_C_mul]
    ring

/-- The projection f ↦ (f(b), b f'(b)) separates all points and preserves every triple. -/
theorem finite_projection (S : Finset K[X]) : ∃ b : K,
    Set.InjOn (fun f => f.eval b) (S : Set K[X]) ∧
    ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, y≠x →
      (((y.eval b-x.eval b)*((weightedDerivative z).eval b-(weightedDerivative x).eval b)
        -(z.eval b-x.eval b)*((weightedDerivative y).eval b-(weightedDerivative x).eval b)=0)
      ↔ ∃ a : K, z-x=C a*(y-x)) := by
  classical
  let differences := (S ×ˢ S).image (fun pair => pair.1-pair.2)
  let determinants := ((S ×ˢ S) ×ˢ S).image
    (fun triple => determinant (triple.1.2-triple.1.1) (triple.2-triple.1.1))
  obtain ⟨b,good⟩ := avoid_roots (differences∪determinants)
  refine ⟨b,?_ ,?_⟩
  · intro x hx y hy equal
    by_contra ne
    have hx' : x∈S := Finset.mem_coe.mp hx
    have hy' : y∈S := Finset.mem_coe.mp hy
    have m : x-y∈differences := Finset.mem_image.mpr
      ⟨(x,y),Finset.mem_product.mpr ⟨hx',hy'⟩,rfl⟩
    exact good (x-y) (Finset.mem_union_left _ m) (sub_ne_zero.mpr ne)
      (by simp only [Polynomial.eval_sub,equal,sub_self])
  · intro x hx y hy z hz diff
    have m : determinant (y-x) (z-x) ∈ determinants := Finset.mem_image.mpr
      ⟨((x,y),z),Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hz⟩,rfl⟩
    have separate : (determinant (y-x) (z-x)).eval b=0 ↔ determinant (y-x) (z-x)=0 := by
      constructor
      · intro h
        by_contra nonzero
        exact good _ (Finset.mem_union_right _ m) nonzero h
      · intro h
        rw [h,Polynomial.eval_zero]
    have eq := separate.trans (determinant_zero_iff (sub_ne_zero.mpr diff))
    simpa only [eval_determinant,Polynomial.eval_sub,weighted_sub] using eq

end Erdos101ProjectionPolynomial

#print axioms Erdos101ProjectionPolynomial.determinant_zero_iff
#print axioms Erdos101ProjectionPolynomial.finite_projection
