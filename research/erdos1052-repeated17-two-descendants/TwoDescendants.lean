import SimpleSources

/-! A seed prime in residue class 17 modulo 32 forces two distinct
simple descendants outside residue class one modulo 16. -/

namespace Erdos1052Repeated17

open Finset Erdos1052BinaryLayers
open private modulus_of_all_factors from PrimitiveLayers

def ReachesOutside (n p r : ℕ) : Prop :=
  r∈outside n ∧ (r∣p+1 ∨
    ∃ q, q∈outside n ∧ q%16=9 ∧ q∣p+1 ∧ r∣q+1)

private theorem factor_of_nonunit_residue {k z : ℕ} (hz : 0<z) (hne : ¬ z≡1 [MOD k]) :
    ∃ r, r.Prime ∧ r∣z ∧ ¬ r≡1 [MOD k] := by
  by_contra! hb
  exact hne (modulus_of_all_factors k z hz hb)

private theorem odd_factor_ne_two {z p : ℕ} (hz : Odd z) (hd : p∣z) : p≠2 := by
  rintro rfl
  exact Nat.not_even_iff_odd.mpr hz (even_iff_two_dvd.mpr hd)

private theorem half_dvd {p : ℕ} (h : p%2=1) : (p+1)/2∣p+1 :=
  ⟨2,by omega⟩

/-- When a root has only one immediate factor outside the class, that
factor is 9 modulo 16 and has a further outside successor of its own. -/
theorem two_descendants {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : UniqueSeventeen n) (hp : p∈n.primeFactors)
    (hv : n.factorization p=1) (h17 : p%32=17) :
    ∃ r s : ℕ, r≠s ∧ ReachesOutside n p r ∧ ReachesOutside n p s := by
  let z := (p+1)/2
  have hz9 : z%16=9 := by dsimp only [z]; omega
  have hzOdd : Odd z := Nat.odd_iff.mpr (by omega)
  have hzD : z∣p+1 := half_dvd (by omega)
  obtain ⟨r,hr,hrZ,hr16⟩ := factor_of_nonunit_residue (k:=16) hzOdd.pos (by
    change ¬ z%16=1
    omega)
  change r%16≠1 at hr16
  have hr2 := odd_factor_ne_two hzOdd hrZ
  have hrP := hrZ.trans hzD
  have hrO := outside_of_successor hn hp hv hr hr2 hr16 hrP
  by_cases hOther : ∃ s, s.Prime ∧ s∣z ∧ s%16≠1 ∧ s≠r
  · obtain ⟨s,hs,hsZ,hs16,hsr⟩ := hOther
    have hsP := hsZ.trans hzD
    have hsO := outside_of_successor hn hp hv hs (odd_factor_ne_two hzOdd hsZ) hs16 hsP
    exact ⟨r,s,hsr.symm,⟨hrO,Or.inl hrP⟩,⟨hsO,Or.inl hsP⟩⟩
  push Not at hOther
  obtain ⟨k,hz⟩ := hrZ
  obtain ⟨hrN,_,_,hrV⟩ := outside_simple hn hu hrO
  have hk0 : 0<k := by
    by_contra! h
    have hzero : k=0 := by omega
    simp only [hzero,mul_zero] at hz
    exact hzOdd.pos.ne' hz
  have hrK : ¬r∣k := by
    intro hrk
    have hSquare : r^2∣z := by
      rw [pow_two,hz]
      exact Nat.mul_dvd_mul_left _ hrk
    exact no_square_supplier hn hr hr2 hrV hp (successor_supply hv (hSquare.trans hzD))
  have hAll (s : ℕ) (hs : s.Prime) (hsK : s∣k) : s≡1 [MOD 16] := by
    change s%16=1
    by_contra hs16
    have hsZ : s∣z := hsK.trans (hz ▸ dvd_mul_left k r)
    have he := hOther s hs hsZ hs16
    exact hrK (he ▸ hsK)
  have hkmod := modulus_of_all_factors 16 k hk0 hAll
  have hRmod : z≡r [MOD 16] := by
    rw [hz]
    simpa only [mul_one] using (Nat.ModEq.refl r).mul hkmod
  change z%16=r%16 at hRmod
  have hr9 : r%16=9 := by omega
  let w := (r+1)/2
  have hw5 : w%8=5 := by dsimp only [w]; omega
  have hwOdd : Odd w := Nat.odd_iff.mpr (by omega)
  have hwD : w∣r+1 := half_dvd (by omega)
  obtain ⟨s,hs,hsW,hs8⟩ := factor_of_nonunit_residue (k:=8) hwOdd.pos (by
    change ¬ w%8=1
    omega)
  change s%8≠1 at hs8
  have hs16 : s%16≠1 := by omega
  have hsR := hsW.trans hwD
  have hsO := outside_of_successor hn hrN hrV hs (odd_factor_ne_two hwOdd hsW) hs16 hsR
  have hrs : r≠s := by
    intro he
    rw [←he] at hsR
    exact hr.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl r)).mpr hsR)
  exact ⟨r,s,hrs,⟨hrO,Or.inl hrP⟩,⟨hsO,Or.inr ⟨r,hrO,hr9,hrP,hsR⟩⟩⟩

/-- Different simple roots cannot share an outside descendant within
the first two levels of the indicated form. -/
theorem root_of_descendant_unique {n p q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : UniqueSeventeen n)
    (hp : p∈n.primeFactors) (hpv : n.factorization p=1) (hp16 : p%16=1)
    (hq : q∈n.primeFactors) (hqv : n.factorization q=1) (hq16 : q%16=1)
    (hpr : ReachesOutside n p r) (hqr : ReachesOutside n q r) : p=q := by
  have ⟨_,hr,hr2,hrv⟩ := outside_simple hn hu hpr.1
  have compare {x y : ℕ} (hx : x∈n.primeFactors) (hxv : n.factorization x=1)
      (hy : y∈n.primeFactors) (hyv : n.factorization y=1)
      (hxD : r∣x+1) (hyD : r∣y+1) : x=y :=
    unique_supplier hn hr hr2 hrv hx hy (successor_supply hxv hxD) (successor_supply hyv hyD)
  rcases hpr.2 with pD | ⟨x,hx,hx9,hxp,hxr⟩
  · rcases hqr.2 with qD | ⟨y,hy,hy9,_,hyr⟩
    · exact compare hp hpv hq hqv pD qD
    · have ⟨hyN,_,_,hyv⟩ := outside_simple hn hu hy
      have he := compare hp hpv hyN hyv pD hyr
      omega
  · have ⟨hxN,hxPrime,hx2,hxv⟩ := outside_simple hn hu hx
    rcases hqr.2 with qD | ⟨y,hy,_,hyq,hyr⟩
    · have he := compare hxN hxv hq hqv hxr qD
      omega
    · have ⟨hyN,_,_,hyv⟩ := outside_simple hn hu hy
      have he := compare hxN hxv hyN hyv hxr hyr
      rw [←he] at hyq
      exact unique_supplier hn hxPrime hx2 hxv hp hq (successor_supply hpv hxp) (successor_supply hqv hyq)

#print axioms two_descendants
#print axioms root_of_descendant_unique

end Erdos1052Repeated17
