import ShiftReduction
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.IntervalCases

/-! Obstructions on the leading coefficient and shift step of rational quartic families. -/

namespace Erdos396QuarticFibers

open Polynomial

def QuarticFactors {R : Type*} [CommRing R] (a₃ a₂ a₁ a₀ : R) : Prop :=
  ∃ u v s w : R, u+s=a₃ ∧ v+w+u*s=a₂ ∧ u*w+s*v=a₁ ∧ v*w=a₀

private noncomputable def monicQuartic {R : Type*} [CommRing R] (a₃ a₂ a₁ a₀ : R) : R[X] :=
  X^4 + (C a₃*X^3 + C a₂*X^2 + C a₁*X + C a₀)

private theorem quadratic_product {R : Type*} [CommRing R] (u v s w : R) :
    quadraticPoly u v * quadraticPoly s w =
      monicQuartic (u+s) (v+w+u*s) (u*w+s*v) (v*w) := by
  simp only [monicQuartic,quadraticPoly,map_add,map_mul]
  ring

/-- The four coefficient equations are equivalent to the exact polynomial product. -/
theorem quartic_factors_iff {R : Type*} [CommRing R] (a₃ a₂ a₁ a₀ : R) :
    QuarticFactors a₃ a₂ a₁ a₀ ↔
      ∃ u v s w : R,
        (X^2+(C u*X+C v)) * (X^2+(C s*X+C w)) =
          X^4+(C a₃*X^3+C a₂*X^2+C a₁*X+C a₀) := by
  constructor
  · rintro ⟨u,v,s,w,rfl,rfl,rfl,rfl⟩
    exact ⟨u,v,s,w,quadratic_product u v s w⟩
  · rintro ⟨u,v,s,w,h⟩
    change quadraticPoly u v * quadraticPoly s w = monicQuartic a₃ a₂ a₁ a₀ at h
    rw [quadratic_product] at h
    have h₃ := congrArg (fun f : R[X] => f.coeff 3) h
    have h₂ := congrArg (fun f : R[X] => f.coeff 2) h
    have h₁ := congrArg (fun f : R[X] => f.coeff 1) h
    have h₀ := congrArg (fun f : R[X] => f.coeff 0) h
    refine ⟨u,v,s,w,?_,?_,?_,?_⟩
    · simpa [monicQuartic,coeff_X_pow,-map_add,-map_mul] using h₃
    · simpa [monicQuartic,coeff_X_pow,-map_add,-map_mul] using h₂
    · simpa [monicQuartic,coeff_X_pow,-map_add,-map_mul] using h₁
    · simpa [monicQuartic,coeff_X_pow,-map_add,-map_mul] using h₀

private theorem scale_factors {R : Type*} [CommRing R] {a b c d : R} (L : R)
    (h : QuarticFactors a b c d) : QuarticFactors (L*a) (L^2*b) (L^3*c) (L^4*d) := by
  obtain ⟨u,v,s,w,h₃,h₂,h₁,h₀⟩ := h
  refine ⟨L*u,L^2*v,L*s,L^2*w,?_,?_,?_,?_⟩
  · rw [←h₃]; ring
  · rw [←h₂]; ring
  · rw [←h₁]; ring
  · rw [←h₀]; ring

private theorem depress_factors {R : Type*} [CommRing R] {a b c d : R}
    (h : QuarticFactors a b c d) :
    Balanced (16*b-6*a^2) (64*c-32*a*b+8*a^3)
      (256*d-64*c*a+16*b*a^2-3*a^4) := by
  obtain ⟨u,v,s,w,h₃,h₂,h₁,h₀⟩ := h
  refine ⟨4*u-2*a,a^2-4*u*a+16*v,a^2-4*s*a+16*w,?_,?_,?_⟩
  · rw [←h₃,←h₂]
    ring
  · rw [←h₃,←h₂,←h₁]
    ring
  · rw [←h₃,←h₂,←h₁,←h₀]
    ring

/-- Scale by the original leading coefficient and clear the denominator
in the translation that removes the cubic coefficient. -/
theorem integer_normalization {L a b c d : ℤ} (hL : L ≠ 0)
    (h : QuarticFactors ((a:ℚ)/L) ((b:ℚ)/L) ((c:ℚ)/L) ((d:ℚ)/L)) :
    Balanced (16*(L*b)-6*a^2) (64*(L^2*c)-32*a*(L*b)+8*a^3)
      (256*(L^3*d)-64*(L^2*c)*a+16*(L*b)*a^2-3*a^4) := by
  have hLQ : (L:ℚ) ≠ 0 := by exact_mod_cast hL
  have hScaled : QuarticFactors (a:ℚ) ((L:ℚ)*b) ((L:ℚ)^2*c) ((L:ℚ)^3*d) := by
    have hs := scale_factors (L:ℚ) h
    have h₃ : (L:ℚ)*((a:ℚ)/L)=(a:ℚ) := by field_simp
    have h₂ : (L:ℚ)^2*((b:ℚ)/L)=(L:ℚ)*b := by field_simp
    have h₁ : (L:ℚ)^3*((c:ℚ)/L)=(L:ℚ)^2*c := by field_simp
    have h₀ : (L:ℚ)^4*((d:ℚ)/L)=(L:ℚ)^3*d := by field_simp
    rwa [h₃,h₂,h₁,h₀] at hs
  apply balanced_rat_to_int
  push_cast
  exact depress_factors hScaled

/-- If the leading coefficient and the shift step are units at an odd
prime, a complete interval of balanced quartic shifts is possible
there only in the pure translated case with p = 3 mod 4. -/
theorem rational_shift_obstruction {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (L a b c d step : ℤ)
    (h : ∀ i : ℕ, i < p →
      QuarticFactors ((a:ℚ)/L) ((b:ℚ)/L) ((c:ℚ)/L) (((d-step*i:ℤ):ℚ)/L)) :
    (p:ℤ) ∣ L*step ∨
      ((p:ℤ) ∣ 16*L*b-6*a^2) ∧ ((p:ℤ) ∣ 64*L^2*c-32*a*L*b+8*a^3) ∧ p%4=3 := by
  by_cases hBad : (p:ℤ) ∣ L*step
  · exact Or.inl hBad
  right
  have hL : L ≠ 0 := fun hl => hBad (by simp [hl])
  have hCast : (L:ZMod p)*(step:ZMod p) ≠ 0 := by
    simpa only [Int.cast_mul] using
      (mt (ZMod.intCast_zmod_eq_zero_iff_dvd (L*step) p).mp hBad)
  have hLUnit : (L:ZMod p) ≠ 0 := fun hl => hCast (by rw [hl,zero_mul])
  have hStepUnit : (step:ZMod p) ≠ 0 := fun hs => hCast (by rw [hs,mul_zero])
  have : Fact (2 < p) := ⟨hp2⟩
  have hTwo : (2:ZMod p) ≠ 0 := by
    intro hz
    apply ZMod.neg_one_ne_one (n := p)
    linear_combination -hz
  let newStep : ℤ := 256*L^3*step
  let newConst : ℤ := 256*(L^3*d)-64*(L^2*c)*a+16*(L*b)*a^2-3*a^4
  have hNewStep : ¬ (p:ℤ) ∣ newStep := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    dsimp only [newStep]
    push_cast
    have h256 : (256:ZMod p) ≠ 0 := by
      rw [show (256:ZMod p)=(2:ZMod p)^8 by norm_num]
      exact pow_ne_zero _ hTwo
    exact mul_ne_zero (mul_ne_zero h256 (pow_ne_zero _ hLUnit)) hStepUnit
  have hShift (i : ℕ) (hi : i < p) :
      Balanced (16*(L*b)-6*a^2) (64*(L^2*c)-32*a*(L*b)+8*a^3) (newConst-newStep*i) := by
    have hEq :
        256*(L^3*(d-step*(i:ℤ)))-64*(L^2*c)*a+16*(L*b)*a^2-3*a^4 =
        newConst-newStep*i := by
      dsimp [newConst,newStep]
      ring
    rw [←hEq]
    exact integer_normalization hL (h i hi)
  obtain ⟨hA,hB,hP⟩ := integer_shift_obstruction hp2 _ _ newConst newStep hNewStep hShift
  have hA' : 16*(L*b)-6*a^2 = 16*L*b-6*a^2 := by ring
  have hB' : 64*(L^2*c)-32*a*(L*b)+8*a^3 = 64*L^2*c-32*a*L*b+8*a^3 := by ring
  rw [hA'] at hA
  rw [hB'] at hB
  exact ⟨hA,hB,hP⟩

/-- Five consecutive balanced rational fibers require bad reduction
of the leading coefficient or the shift step at five. -/
theorem five_shifts {L a b c d step : ℤ}
    (h : ∀ i : ℕ, i < 5 →
      QuarticFactors ((a:ℚ)/L) ((b:ℚ)/L) ((c:ℚ)/L) (((d-step*i:ℤ):ℚ)/L)) :
    (5:ℤ) ∣ L*step := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rcases rational_shift_obstruction (p := 5) (by decide) L a b c d step h with hd | hm
  · exact hd
  · exact (by decide : ¬ (5:ℕ)%4=3).elim <| hm.2.2

/-- The product of the primes 1 modulo 4 through the prescribed width
must divide the leading coefficient times the shift step. -/
theorem forced_prime_product {width : ℕ} {L a b c d step : ℤ}
    (h : ∀ i : ℕ, i < width →
      QuarticFactors ((a:ℚ)/L) ((b:ℚ)/L) ((c:ℚ)/L) (((d-step*i:ℤ):ℚ)/L)) :
    (∏ p ∈ (Finset.range (width+1)).filter (fun p => p.Prime ∧ p%4=1), (p:ℤ)) ∣ L*step := by
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hNe
    have hpPrime := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2.1
    have hqPrime := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2.1
    exact ((Nat.coprime_primes hpPrime hqPrime).mpr hNe).isCoprime
  · intro p hp
    obtain ⟨hpRange,hpPrime,hpMod⟩ := Finset.mem_filter.mp hp
    have hpSize := Nat.le_of_lt_succ (Finset.mem_range.mp hpRange)
    have : Fact p.Prime := ⟨hpPrime⟩
    have hp2 : 2 < p := by have := hpPrime.two_le; omega
    rcases rational_shift_obstruction hp2 L a b c d step (fun i hi => h i (hi.trans_le hpSize))
      with hpD | hpPure
    · exact hpD
    · omega

/-- Four consecutive fibers can split over the field with five elements. -/
theorem four_fibers_mod_five (i : ℕ) (hi : i < 4) :
    Balanced (1 : ZMod 5) 0 (1-(i:ZMod 5)) := by
  interval_cases i
  · exact ⟨1,1,1,by decide,by decide,by decide⟩
  · exact ⟨0,0,1,by decide,by decide,by decide⟩
  · exact ⟨0,3,3,by decide,by decide,by decide⟩
  · exact ⟨0,2,4,by decide,by decide,by decide⟩

#print axioms Erdos396QuarticFibers.quartic_factors_iff
#print axioms Erdos396QuarticFibers.rational_shift_obstruction
#print axioms Erdos396QuarticFibers.five_shifts
#print axioms Erdos396QuarticFibers.four_fibers_mod_five
#print axioms Erdos396QuarticFibers.forced_prime_product

end Erdos396QuarticFibers
