import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Constant fibers of depressed quartics that split into two quadratics. -/

namespace Erdos396QuarticFibers

open Finset Polynomial

def Balanced {R : Type*} [CommRing R] (a b c : R) : Prop :=
  ∃ u v w : R, v+w-u^2=a ∧ u*(w-v)=b ∧ v*w=c

section PrimeField

variable {p : ℕ} [Fact p.Prime]

private def nonzeroSquares (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  (univ.erase 0).image (fun x : ZMod p => x^2)

private theorem sq_mem_nonzero {x : ZMod p} (hx : x ≠ 0) :
    x^2 ∈ nonzeroSquares p :=
  mem_image.mpr ⟨x,mem_erase.mpr ⟨hx,mem_univ _⟩,rfl⟩

private theorem sq_mem_all (x : ZMod p) : x^2 ∈ insert 0 (nonzeroSquares p) := by
  by_cases h : x=0
  · simp [h]
  · exact mem_insert_of_mem (sq_mem_nonzero h)

private theorem nonzero_square_card (hp2 : 2 < p) :
    (nonzeroSquares p).card ≤ p/2 := by
  let f : (ZMod p)[X] := X^(p/2)-C 1
  have hm : p/2 ≠ 0 := by omega
  have hDeg : f.natDegree = p/2 := by
    dsimp [f]
    exact natDegree_X_pow_sub_C
  have hNonzero : f ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hDeg
    exact hm hDeg.symm
  have hSub : nonzeroSquares p ⊆ f.roots.toFinset := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    have hx0 := (mem_erase.mp hx).1
    have hSquare : IsSquare (x^2) := (isSquare_iff_exists_sq _).mpr ⟨x,rfl⟩
    have hPow := (ZMod.euler_criterion p (pow_ne_zero _ hx0)).mp hSquare
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hNonzero).mpr
    simp [IsRoot,f,hPow]
  calc
    _ ≤ f.roots.toFinset.card := card_le_card hSub
    _ ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ p/2 := (card_roots' _).trans_eq hDeg

private theorem missing_of_card_lt {s : Finset (ZMod p)} (h : s.card < p) :
    ∃ c : ZMod p, c ∉ s := by
  by_contra! hall
  have hSub : (univ : Finset (ZMod p)) ⊆ s := fun c _ => hall c
  have hLe := card_le_card hSub
  rw [card_univ, ZMod.card] at hLe
  omega

private theorem two_nonzero (hp2 : 2 < p) : (2 : ZMod p) ≠ 0 := by
  change ((2:ℕ) : ZMod p) ≠ 0
  intro h
  have hLe := Nat.le_of_dvd (by decide : 0 < (2:ℕ))
    ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  omega

private theorem four_nonzero (hp2 : 2 < p) : (4 : ZMod p) ≠ 0 := by
  rw [show (4:ZMod p)=(2:ZMod p)^2 by ring]
  exact pow_ne_zero _ (two_nonzero hp2)

private theorem missing_of_nonzero_linear (hp2 : 2 < p)
    (a b : ZMod p) (hb : b ≠ 0) : ∃ c, ¬ Balanced a b c := by
  let g (s : ZMod p) := ((a+s)^2-b^2/s)/4
  let values := (nonzeroSquares p).image g
  have hBound : values.card < p :=
    (card_image_le.trans (nonzero_square_card hp2)).trans_lt (by omega)
  obtain ⟨c,hc⟩ := missing_of_card_lt hBound
  refine ⟨c,?_⟩
  rintro ⟨u,v,w,huvw,hLinear,hConst⟩
  have hu : u ≠ 0 := by
    intro h
    exact hb (by simpa [h] using hLinear.symm)
  have hDiff : b^2/u^2 = (w-v)^2 := by
    rw [←hLinear,mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero _ hu)]
  have hSum : a+u^2 = v+w := by rw [←huvw]; ring
  have hG : g (u^2)=c := by
    dsimp [g]
    rw [hSum,hDiff,←hConst]
    apply (div_eq_iff (four_nonzero hp2)).mpr
    ring
  exact hc (mem_image.mpr ⟨u^2,sq_mem_nonzero hu,hG⟩)

private theorem missing_even_of_overlap (hp2 : 2 < p) (a : ZMod p)
    (hConic : ∃ u r : ZMod p, u ≠ 0 ∧ r^2+u^2= -2*a) :
    ∃ c, ¬ Balanced a 0 c := by
  let f (s : ZMod p) := (a^2-s)/4
  let g (s : ZMod p) := ((a+s)/2)^2
  let first := (insert 0 (nonzeroSquares p)).image f
  let second := (nonzeroSquares p).image g
  have hFirst : first.card ≤ p/2+1 := by
    exact card_image_le.trans ((card_insert_le _ _).trans (Nat.add_le_add_right (nonzero_square_card hp2) 1))
  have hSecond : second.card ≤ p/2 := card_image_le.trans (nonzero_square_card hp2)
  obtain ⟨u,r,hu,hSquare⟩ := hConic
  have hOverlap : 0 < (first ∩ second).card := by
    apply card_pos.mpr
    refine ⟨g (u^2),mem_inter.mpr ⟨?_, mem_image.mpr ⟨_,sq_mem_nonzero hu,rfl⟩⟩⟩
    refine mem_image.mpr ⟨(u*r)^2,sq_mem_all _,?_⟩
    dsimp [f,g]
    rw [div_pow, show (2:ZMod p)^2=4 by ring]
    congr 1
    linear_combination -u^2*hSquare
  have hCards := card_union_add_card_inter first second
  have hBound : (first ∪ second).card < p := by
    have hOdd := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
    omega
  obtain ⟨c,hc⟩ := missing_of_card_lt hBound
  refine ⟨c,?_⟩
  rintro ⟨x,v,w,hSum,hLinear,hConst⟩
  apply hc
  by_cases hx : x=0
  · subst x
    have hVW : v+w=a := by simpa using hSum
    apply mem_union_left
    refine mem_image.mpr ⟨(v-w)^2,sq_mem_all _,?_⟩
    dsimp [f]
    rw [←hVW,←hConst]
    apply (div_eq_iff (four_nonzero hp2)).mpr
    ring
  · have hwv : w=v := sub_eq_zero.mp ((mul_eq_zero.mp hLinear).resolve_left hx)
    subst w
    apply mem_union_right
    refine mem_image.mpr ⟨x^2,sq_mem_nonzero hx,?_⟩
    dsimp [g]
    have hV : (a+x^2)/2=v := by
      apply (div_eq_iff (two_nonzero hp2)).mpr
      rw [←hSum]
      ring
    rwa [hV,pow_two]

private theorem conic_of_nonzero (hp2 : 2 < p) {a : ZMod p} (ha : a ≠ 0) :
    ∃ u r : ZMod p, u ≠ 0 ∧ r^2+u^2= -2*a := by
  obtain ⟨u,r,hur⟩ := ZMod.sq_add_sq p (-2*a)
  by_cases hu : u=0
  · refine ⟨r,u,?_,hur⟩
    intro hr
    have hZero : (-2 : ZMod p)*a=0 := by rw [←hur,hu,hr]; ring
    exact ha ((mul_eq_zero.mp hZero).resolve_left (neg_ne_zero.mpr (two_nonzero hp2)))
  · exact ⟨u,r,hu,by rwa [add_comm]⟩

theorem missing_fiber (hp2 : 2 < p) (a b : ZMod p)
    (h : a ≠ 0 ∨ b ≠ 0 ∨ IsSquare (-1 : ZMod p)) : ∃ c, ¬ Balanced a b c := by
  by_cases hb : b=0
  · subst b
    apply missing_even_of_overlap hp2
    by_cases ha : a=0
    · subst a
      have hMinus : IsSquare (-1 : ZMod p) :=
        (h.resolve_left (by simp)).resolve_left (by simp)
      obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hMinus
      exact ⟨1,r,one_ne_zero,by rw [←hr]; ring⟩
    · exact conic_of_nonzero hp2 ha
  · exact missing_of_nonzero_linear hp2 a b hb

private theorem square_or_neg_square (hp3 : p%4=3) (z : ZMod p) :
    IsSquare z ∨ IsSquare (-z) := by
  by_cases hz : z=0
  · left
    rw [hz]
    exact IsSquare.zero
  have hSq : (z^(p/2))^2=(1:ZMod p)^2 := by
    rw [one_pow,←pow_mul, show (p/2)*2=p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hz
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hSq with hPos | hNeg
  · exact Or.inl ((ZMod.euler_criterion p hz).mpr hPos)
  · right
    apply (ZMod.euler_criterion p (neg_ne_zero.mpr hz)).mpr
    have hOdd : Odd (p/2) := Nat.odd_iff.mpr (by omega)
    rw [show -z=(-1)*z by ring,mul_pow,hOdd.neg_one_pow,hNeg]
    ring

private theorem pure_fibers (hp3 : p%4=3) (c : ZMod p) : Balanced 0 0 c := by
  rcases square_or_neg_square hp3 c with hc | hc
  · obtain ⟨v,hv⟩ := (isSquare_iff_exists_sq _).mp hc
    rcases square_or_neg_square hp3 (2*v) with h | h
    · obtain ⟨u,hu⟩ := (isSquare_iff_exists_sq _).mp h
      refine ⟨u,v,v,?_,by simp,?_⟩
      · linear_combination hu
      · rw [hv,pow_two]
    · obtain ⟨u,hu⟩ := (isSquare_iff_exists_sq _).mp h
      refine ⟨u,-v,-v,?_,by simp,?_⟩
      · linear_combination hu
      · rw [hv]
        ring
  · obtain ⟨v,hv⟩ := (isSquare_iff_exists_sq _).mp hc
    refine ⟨0,-v,v,by ring,by ring,?_⟩
    linear_combination hv

/-- All constant fibers split into two monic quadratics precisely in the
pure quartic case over primes congruent to 3 modulo 4. -/
theorem all_fibers_iff (hp2 : 2 < p) (a b : ZMod p) :
    (∀ c : ZMod p, Balanced a b c) ↔ a=0 ∧ b=0 ∧ p%4=3 := by
  constructor
  · intro h
    have hNone : ¬ (a ≠ 0 ∨ b ≠ 0 ∨ IsSquare (-1 : ZMod p)) := by
      intro hBad
      obtain ⟨c,hc⟩ := missing_fiber hp2 a b hBad
      exact hc (h c)
    refine ⟨by by_contra hA; exact hNone (Or.inl hA), ?_, ?_⟩
    · by_contra hB
      exact hNone (Or.inr (Or.inl hB))
    · by_contra hp3
      exact hNone (Or.inr (Or.inr (ZMod.exists_sq_eq_neg_one_iff.mpr hp3)))
  · rintro ⟨rfl,rfl,hp3⟩
    exact pure_fibers hp3

end PrimeField

#print axioms Erdos396QuarticFibers.all_fibers_iff

end Erdos396QuarticFibers
