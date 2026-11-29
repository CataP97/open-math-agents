import SourceValuation
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.IntervalCases

/-! Moving from source divisibility to an exact half-order and reciprocity. -/

namespace Erdos1052EvenLayer

private theorem source_base_nonzero {p q e : ℕ} (hp : p.Prime) (he : e ≠ 0)
    (h : p ∣ q^e+1) : (q : ZMod p) ≠ 0 := by
  intro hZero
  have hq := (ZMod.natCast_eq_zero_iff q p).mp hZero
  exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow hq he)).mp h)

/-- A minus-one power is an odd multiple of the exact half-order. -/
theorem source_order {p q e : ℕ} (hp : p.Prime) (hp2 : 2 < p) (he : e ≠ 0)
    (hSource : p ∣ q^e+1) :
    ∃ d : ℕ, 0 < d ∧ orderOf (q : ZMod p) = 2*d ∧ 2*d ∣ p-1 ∧
      p ∣ q^d+1 ∧ ∃ k : ℕ, Odd k ∧ e=d*k := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨hp2⟩
  have hSign := dvd_pow_add_one_iff.mp hSource
  have hOrdNeg : orderOf (-1 : ZMod p) = 2 := by
    rw [orderOf_neg_one, ZMod.ringChar_zmod_n, if_neg (by omega)]
  have hOrdEven := orderOf_pow_dvd (x := (q : ZMod p)) e
  rw [hSign,hOrdNeg] at hOrdEven
  obtain ⟨d,hOrd⟩ := hOrdEven
  have hPeriod := ZMod.orderOf_dvd_card_sub_one (source_base_nonzero hp he hSource)
  have hOrdPos := Nat.pos_of_dvd_of_pos hPeriod (by omega : 0 < p-1)
  have hd : 0 < d := by omega
  have hSq : ((q : ZMod p)^d)^2 = (1 : ZMod p)^2 := by
    rw [one_pow, ← pow_mul, Nat.mul_comm d 2, ←hOrd, pow_orderOf_eq_one]
  have hRoot : (q : ZMod p)^d = -1 := by
    apply (eq_or_eq_neg_of_sq_eq_sq _ _ hSq).resolve_left
    intro hOne
    have hDiv := orderOf_dvd_of_pow_eq_one hOne
    have hLe := Nat.le_of_dvd hd hDiv
    omega
  have hReduced : (q : ZMod p)^(e%orderOf (q : ZMod p)) = (q : ZMod p)^d := by
    rw [pow_mod_orderOf, hSign, hRoot]
  have hMod : e%orderOf (q : ZMod p)=d := pow_injOn_Iio_orderOf
    (show _ ∈ Set.Iio _ from Nat.mod_lt _ hOrdPos)
    (show d ∈ Set.Iio _ from by show d < orderOf (q : ZMod p); omega)
    hReduced
  refine ⟨d,hd,hOrd,hOrd ▸ hPeriod,dvd_pow_add_one_iff.mpr hRoot,2*(e/(2*d))+1,?_,?_⟩
  · exact ⟨e/(2*d), rfl⟩
  · have hDecomp := Nat.mod_add_div e (orderOf (q : ZMod p))
    rw [hMod,hOrd] at hDecomp
    calc
      e = d+(2*d)*(e/(2*d)) := hDecomp.symm
      _ = d*(2*(e/(2*d))+1) := by ring

/-- The (2)-source primes lie in cyclotomic layers of order (4d). -/
theorem binary_order {p u : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hu : Odd u) (hSource : p ∣ 2^(2*u)+1) :
    ∃ d : ℕ, Odd d ∧ d ∣ u ∧ orderOf (2 : ZMod p)=4*d ∧
      4*d ∣ p-1 ∧ p ∣ 2^(2*d)+1 := by
  obtain ⟨v,_,hOrd,hPeriod,hRoot,k,hk,hExp⟩ :=
    source_order hp hp2 (show 2*u ≠ 0 by have := hu.pos; omega) hSource
  have hkMod := Nat.odd_iff.mp hk
  have hEvenV : 2 ∣ v := by
    have hMod := congrArg (fun a : ℕ => a%2) hExp
    rw [Nat.mul_mod v k 2,hkMod,Nat.mul_one,Nat.mod_mod] at hMod
    omega
  obtain ⟨d,hd⟩ := hEvenV
  have hProduct : u=d*k := by
    rw [hd, Nat.mul_assoc] at hExp
    omega
  have hOdd := Nat.Odd.of_mul_left (hProduct ▸ hu)
  have hOrd' : orderOf (2 : ZMod p)=4*d := by
    norm_cast at hOrd
    rw [hOrd, hd]
    ring
  have hPeriod' : 4*d ∣ p-1 := by
    rw [hd,← Nat.mul_assoc] at hPeriod
    exact hPeriod
  exact ⟨d,hOdd,⟨k,hProduct⟩,hOrd',hPeriod',hd ▸ hRoot⟩

theorem binary_prime_one_mod_four {p u : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hu : Odd u) (hSource : p ∣ 2^(2*u)+1) : p%4=1 := by
  obtain ⟨d,_,_,_,hDvd,_⟩ := binary_order hp hp2 hu hSource
  have hFour := (dvd_mul_right 4 d).trans hDvd
  omega

/-- An odd source exponent can only use a quadratic residue when
the target prime is 1 modulo 4. -/
theorem odd_source_square {p q e : ℕ} (hp : p.Prime) (hp4 : p%4=1)
    (he : Odd e) (hSource : p ∣ q^e+1) : IsSquare (q : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hq := source_base_nonzero hp he.pos.ne' hSource
  have hSign := dvd_pow_add_one_iff.mp hSource
  obtain ⟨k,rfl⟩ := he
  have hSquare : IsSquare (((q : ZMod p)^k)^2) :=
    (isSquare_iff_exists_sq _).mpr ⟨(q : ZMod p)^k,rfl⟩
  have hMinus : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  have hMul : (q : ZMod p)*((q : ZMod p)^k)^2 = -1 := by
    rw [← pow_mul, ← pow_succ', Nat.mul_comm k 2]
    exact hSign
  have hRatio := (eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hq))).mpr hMul
  exact hRatio ▸ hMinus.div hSquare

/-- At primes 5 modulo 8, every even source exponent is 2 modulo 4,
and its base is a quadratic nonresidue. -/
theorem even_source_nonsquare {p q e : ℕ} (hp : p.Prime) (hp8 : p%8=5)
    (he : Even e) (he0 : e ≠ 0) (hSource : p ∣ q^e+1) :
    e%4=2 ∧ ¬ IsSquare (q : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨by omega⟩
  let m := p/4
  have hm : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have hpSize : p-1=4*m := by dsimp [m]; omega
  have hpHalf : p/2=2*m := by dsimp [m]; omega
  have hq := source_base_nonzero hp he0 hSource
  have hSign := dvd_pow_add_one_iff.mp hSource
  have hPeriod := ZMod.pow_card_sub_one_eq_one hq
  have hReject {r : ℕ} (hE : e*m=(p-1)*r) : False := by
    have hP := congrArg (fun x : ZMod p => x^m) hSign
    change ((q : ZMod p)^e)^m = (-1 : ZMod p)^m at hP
    rw [hm.neg_one_pow, ← pow_mul, hE, pow_mul, hPeriod, one_pow] at hP
    exact ZMod.neg_one_ne_one hP.symm
  have hNotFour : ¬ 4 ∣ e := by
    rintro ⟨r,hr⟩
    apply hReject (r := r)
    rw [hr,hpSize]
    ring
  obtain ⟨r,hr⟩ := even_iff_two_dvd.mp he
  refine ⟨by omega,?_⟩
  intro hSquare
  have hHalf := (ZMod.euler_criterion p hq).mp hSquare
  have hEq : e*m=(p/2)*r := by rw [hr,hpHalf]; ring
  have hP := congrArg (fun x : ZMod p => x^m) hSign
  change ((q : ZMod p)^e)^m = (-1 : ZMod p)^m at hP
  rw [hm.neg_one_pow, ← pow_mul, hEq, pow_mul, hHalf, one_pow] at hP
  exact ZMod.neg_one_ne_one hP.symm

/-- An odd power of 5 can supply a different prime from a (2mod4)
binary exponent only at residues 1 and 4 modulo 5. -/
theorem five_odd_source_residue {p e : ℕ} (hp : p.Prime) (hp4 : p%4=1)
    (he : Odd e) (hSource : p ∣ 5^e+1) : p%5=1 ∨ p%5=4 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 := source_base_nonzero hp he.pos.ne' hSource
  have hp5 : p ≠ 5 := by
    intro h
    subst p
    exact h5 (by decide)
  have hLeg := (legendreSym.eq_one_iff' (p := p) h5).mpr (odd_source_square hp hp4 he hSource)
  have hReciprocity := legendreSym.quadratic_reciprocity_one_mod_four (q := 5) hp4 (by decide)
  have hCast : (p : ZMod 5) ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hp).mp ((ZMod.natCast_eq_zero_iff p 5).mp h) with h1 | h2
    · omega
    · exact hp5 h2.symm
  obtain ⟨r,hr⟩ := (legendreSym.eq_one_iff' (p := 5) hCast).mp
    (hReciprocity.trans hLeg)
  have hv := congrArg ZMod.val hr
  rw [ZMod.val_natCast, ZMod.val_mul] at hv
  have hrLt := ZMod.val_lt r
  have hpMod : p%5 ≠ 0 := by
    intro h
    exact hCast ((ZMod.natCast_eq_zero_iff p 5).mpr (Nat.dvd_of_mod_eq_zero h))
  interval_cases h : r.val <;> norm_num [h] at hv ⊢ <;> omega

#print axioms Erdos1052EvenLayer.source_order
#print axioms Erdos1052EvenLayer.binary_order
#print axioms Erdos1052EvenLayer.odd_source_square
#print axioms Erdos1052EvenLayer.even_source_nonsquare
#print axioms Erdos1052EvenLayer.five_odd_source_residue

end Erdos1052EvenLayer
