import QuadraticPrimeDensity

/-! Root classes and the normalized high digits of a quadratic endpoint. -/

namespace Erdos396QuadraticTails

open Finset Erdos396SmallPrimeDensity Erdos396QuadraticPrimeDensity

def rootClasses (A B C W p : ℕ) : Finset ℕ :=
  (range p).filter fun r => quadratic A B C r % p < W

def quotientQuadratic (A B C p r : ℕ) : ℕ → ℕ :=
  scaledQuadratic 1 (p*A) (2*A*r+B) (quadratic A B C r / p)

private theorem cast_quadratic (A B C p r : ℕ) :
    (quadratic A B C r : ZMod p) = C + A*(r : ZMod p)^2+B*r := by
  push_cast [quadratic,scaledQuadratic]
  ring

private theorem shifted_equality {p A B C i r : ℕ}
    (h : quadratic A B C r % p = i) :
    (C : ZMod p)+A*(r : ZMod p)^2+B*r = i := by
  rw [← cast_quadratic, ← ZMod.natCast_mod (quadratic A B C r) p, h]

private theorem single_shift_roots_le_two {p A B C i : ℕ} (hp : p.Prime)
    (hA : ¬ p ∣ A) :
    ((range p).filter fun r => quadratic A B C r % p = i).card ≤ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  let R := (range p).filter fun r => quadratic A B C r % p = i
  by_cases h : R.Nonempty
  · obtain ⟨x,hx⟩ := h
    have hxEq := shifted_equality (mem_filter.mp hx).2
    let y : ZMod p := -(B : ZMod p) / (A : ZMod p) - (x : ZMod p)
    have hAz : (A : ZMod p) ≠ 0 := fun h => hA ((ZMod.natCast_eq_zero_iff A p).mp h)
    have hCover : R ⊆ {x,y.val} := by
      intro r hr
      obtain ⟨hrRange,hrEq⟩ := mem_filter.mp hr
      have hRel :
          ((r : ZMod p)-(x : ZMod p))*((A : ZMod p)*((r : ZMod p)+(x : ZMod p))+B) = 0 := by
        linear_combination shifted_equality hrEq - hxEq
      apply mem_insert.mpr
      rcases mul_eq_zero.mp hRel with hEq | hLinear
      · left
        have hv := congrArg ZMod.val (sub_eq_zero.mp hEq)
        rwa [ZMod.val_natCast_of_lt (mem_range.mp hrRange),
          ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hx).1)] at hv
      · right
        apply mem_singleton.mpr
        have hrY : (r : ZMod p) = y := by
          unfold y
          apply eq_sub_of_add_eq
          apply (eq_div_iff hAz).mpr
          linear_combination hLinear
        simpa only [ZMod.val_natCast_of_lt (mem_range.mp hrRange)] using congrArg ZMod.val hrY
    exact (card_le_card hCover).trans card_le_two
  · change R.card ≤ 2
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    decide

theorem root_classes_card {p A : ℕ} (hp : p.Prime) (hA : ¬p ∣ A) (B C W : ℕ) :
    (rootClasses A B C W p).card ≤ 2*W := by
  classical
  let R (i : ℕ) := (range p).filter fun r => quadratic A B C r % p = i
  have hCover : rootClasses A B C W p ⊆ (range W).biUnion R := by
    intro r hr
    obtain ⟨hrP,hrW⟩ := mem_filter.mp hr
    exact mem_biUnion.mpr ⟨quadratic A B C r % p,mem_range.mpr hrW,mem_filter.mpr ⟨hrP,rfl⟩⟩
  calc
    _ ≤ ((range W).biUnion R).card := card_le_card hCover
    _ ≤ ∑ i ∈ range W, (R i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range W, 2 := sum_le_sum (fun _ _ => single_shift_roots_le_two hp hA)
    _ = _ := by simp [Nat.mul_comm]

/-- A root at a shifted endpoint has invertible derivative when the
corresponding discriminant is nonzero in the residue field. -/
theorem derivative_unit_mod_of_root {p A B C W r : ℕ}
    (hDisc : ∀ i < W, (B : ZMod p)^2+4*A*i ≠ 4*A*C)
    (hr : r ∈ rootClasses A B C W p) : ¬p ∣ 2*A*r+B := by
  let i := quadratic A B C r % p
  have hi : i < W := (mem_filter.mp hr).2
  intro hz
  have hZ := (ZMod.natCast_eq_zero_iff (2*A*r+B) p).mpr hz
  push_cast at hZ
  have hZq : (quadratic A B C r : ZMod p) = i := (ZMod.natCast_mod (quadratic A B C r) p).symm
  have hPoly : (B : ZMod p)^2+4*A*(quadratic A B C r : ZMod p)
      = (2*(A : ZMod p)*r+B)^2+4*A*C := by
    rw [cast_quadratic]
    ring
  rw [hZq,hZ,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at hPoly
  exact hDisc i hi hPoly

theorem derivative_unit_of_root {p A B C W r : ℕ}
    (hTop : B^2+4*A*W < p) (hBase : 4*A*C < p)
    (hDisc : ∀ i < W, B^2+4*A*i ≠ 4*A*C)
    (hr : r ∈ rootClasses A B C W p) : ¬p ∣ 2*A*r+B := by
  apply derivative_unit_mod_of_root _ hr
  intro i hi hPoly
  have hEqZ : ((B^2+4*A*i : ℕ) : ZMod p) = ((4*A*C : ℕ) : ZMod p) := by
    push_cast
    exact hPoly
  have hLt : B^2+4*A*i < p := (Nat.add_le_add_left (Nat.mul_le_mul_left (4*A) hi.le) _).trans_lt hTop
  apply hDisc i hi
  simpa only [ZMod.val_natCast_of_lt hLt,ZMod.val_natCast_of_lt hBase] using congrArg ZMod.val hEqZ

theorem quotient_quadratic_eq {p : ℕ} (hp : 0 < p) (A B C r u : ℕ) :
    quadratic A B C (r+p*u) / p = quotientQuadratic A B C p r u := by
  have hEq : quadratic A B C (r+p*u) =
      quadratic A B C r + p*((p*A)*u^2+(2*A*r+B)*u) := by
    unfold quadratic scaledQuadratic
    ring
  rw [hEq,Nat.add_mul_div_left _ _ hp]
  simp [quotientQuadratic,scaledQuadratic]

theorem quotient_fibers {p A B C r : ℕ} (hp : p.Prime) (hB : ¬p ∣ 2*A*r+B) :
    PeriodicFiberBound p (quotientQuadratic A B C p r) 1 := by
  simpa [quotientQuadratic] using
    scaled_quadratic_periodic_fibers hp 0 (p*A) (2*A*r+B) (quadratic A B C r / p)
      (dvd_mul_right p A) hB

#print axioms root_classes_card
#print axioms derivative_unit_of_root
#print axioms derivative_unit_mod_of_root
#print axioms quotient_fibers
#print axioms quotient_quadratic_eq

end Erdos396QuadraticTails
