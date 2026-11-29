import FiniteFibers
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.ComputeDegree

/-! Passing between rational, integer, and finite-field quartic factors. -/

namespace Erdos396QuarticFibers

open Polynomial

theorem balanced_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {a b c : R} (h : Balanced a b c) : Balanced (f a) (f b) (f c) := by
  obtain ⟨u,v,w,hA,hB,hC⟩ := h
  refine ⟨f u,f v,f w,?_,?_,?_⟩
  · simpa only [map_sub,map_add,map_pow] using congrArg f hA
  · simpa only [map_mul,map_sub] using congrArg f hB
  · simpa only [map_mul] using congrArg f hC

noncomputable def quadraticPoly {R : Type*} [CommRing R] (u v : R) : R[X] :=
  X^2 + (C u*X + C v)

private noncomputable def depressedPoly {R : Type*} [CommRing R] (a b c : R) : R[X] :=
  X^4 + (C a*X^2 + C b*X + C c)

private theorem quadratic_monic {R : Type*} [CommRing R] [Nontrivial R] (u v : R) :
    (quadraticPoly u v).Monic := by
  unfold quadraticPoly
  monicity <;> decide

private theorem depressed_monic {R : Type*} [CommRing R] [Nontrivial R] (a b c : R) :
    (depressedPoly a b c).Monic := by
  unfold depressedPoly
  monicity <;> decide

private theorem balanced_product {R : Type*} [CommRing R] {a b c u v w : R}
    (hA : v+w-u^2=a) (hB : u*(w-v)=b) (hC : v*w=c) :
    quadraticPoly u v * quadraticPoly (-u) w = depressedPoly a b c := by
  rw [←hA,←hB,←hC]
  simp only [quadraticPoly,depressedPoly,map_add,map_sub,map_mul,map_pow,map_neg]
  ring

private theorem quadratic_lifts {f : ℤ[X]} (hf : f.Monic) {u v : ℚ}
    (h : quadraticPoly u v ∣ f.map (algebraMap ℤ ℚ)) :
    ∃ U V : ℤ, (U:ℚ)=u ∧ (V:ℚ)=v := by
  obtain ⟨g,hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hf h
  rw [(quadratic_monic u v).leadingCoeff,C_1,mul_one] at hg
  refine ⟨g.coeff 1,g.coeff 0,?_,?_⟩
  · have he := congrArg (fun f : ℚ[X] => f.coeff 1) hg
    simpa [quadraticPoly,coeff_X_pow] using he
  · have he := congrArg (fun f : ℚ[X] => f.coeff 0) hg
    simpa [quadraticPoly,coeff_X_pow] using he

/-- Rational monic factors of an integer monic quartic have integer coefficients. -/
theorem balanced_rat_to_int (a b c : ℤ)
    (h : Balanced (a:ℚ) (b:ℚ) (c:ℚ)) : Balanced a b c := by
  obtain ⟨u,v,w,hA,hB,hC⟩ := h
  have hProd := balanced_product hA hB hC
  have hMap :
      (depressedPoly a b c).map (algebraMap ℤ ℚ) = depressedPoly (a:ℚ) (b:ℚ) (c:ℚ) := by
    simp [depressedPoly]
  have hLeft : quadraticPoly u v ∣ (depressedPoly a b c).map (algebraMap ℤ ℚ) :=
    ⟨quadraticPoly (-u) w,hMap.trans hProd.symm⟩
  have hRight : quadraticPoly (-u) w ∣ (depressedPoly a b c).map (algebraMap ℤ ℚ) :=
    ⟨quadraticPoly u v,by rw [hMap,←hProd,mul_comm]⟩
  obtain ⟨U,V,hU,hV⟩ := quadratic_lifts (depressed_monic a b c) hLeft
  obtain ⟨_,W,_,hW⟩ := quadratic_lifts (depressed_monic a b c) hRight
  refine ⟨U,V,W,?_,?_,?_⟩
  · exact_mod_cast (show (V:ℚ)+(W:ℚ)-(U:ℚ)^2=(a:ℚ) by rwa [hV,hW,hU])
  · exact_mod_cast (show (U:ℚ)*((W:ℚ)-(V:ℚ))=(b:ℚ) by rwa [hU,hW,hV])
  · exact_mod_cast (show (V:ℚ)*(W:ℚ)=(c:ℚ) by rwa [hV,hW])

private theorem all_residue_fibers {p : ℕ} [Fact p.Prime] (a b c d : ℤ)
    (hd : (d : ZMod p) ≠ 0)
    (h : ∀ i : ℕ, i < p → Balanced a b (c-d*i)) :
    ∀ x : ZMod p, Balanced (a:ZMod p) (b:ZMod p) x := by
  intro x
  let z : ZMod p := ((c:ZMod p)-x)/(d:ZMod p)
  have hz : z*(d:ZMod p)=(c:ZMod p)-x := div_mul_cancel₀ _ hd
  have hResidue : (((c-d*(z.val:ℤ)):ℤ):ZMod p)=x := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    linear_combination -hz
  have hMap := balanced_map (Int.castRingHom (ZMod p)) (h z.val (ZMod.val_lt _))
  change Balanced (a:ZMod p) (b:ZMod p) ((((c-d*(z.val:ℤ)):ℤ)):ZMod p) at hMap
  rwa [hResidue] at hMap

/-- A complete interval of constant shifts at a good odd prime forces
the reductions of both nonconstant depressed coefficients to vanish. -/
theorem integer_shift_obstruction {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (a b c d : ℤ) (hd : ¬ (p:ℤ) ∣ d)
    (h : ∀ i : ℕ, i < p → Balanced a b (c-d*i)) :
    (p:ℤ) ∣ a ∧ (p:ℤ) ∣ b ∧ p%4=3 := by
  have hdCast : (d:ZMod p) ≠ 0 := fun h => hd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  obtain ⟨hA,hB,hP⟩ := (all_fibers_iff hp2 _ _).mp (all_residue_fibers a b c d hdCast h)
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hA,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hB,hP⟩

#print axioms Erdos396QuarticFibers.balanced_rat_to_int
#print axioms Erdos396QuarticFibers.integer_shift_obstruction

end Erdos396QuarticFibers
