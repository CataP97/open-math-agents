import ReflectedCarries

/-! The exact size of the passing residue classes in an odd-length carry block. -/

namespace Erdos396ReflectedCarries

open Finset

abbrev unitCofactors (p s : ℕ) : Finset ℕ :=
  (range (p^s)).filter (fun q => ¬p ∣ q)

abbrev sufficientCofactors (p s e : ℕ) : Finset ℕ :=
  (unitCofactors p s).filter (fun q => e ≤ padicValNat p q.centralBinom)

theorem reflection_mem_units {p s q : ℕ} (hs : 0 < s) (hq : q ∈ unitCofactors p s) :
    p^s-q ∈ unitCofactors p s := by
  obtain ⟨hRange, hUnit⟩ := mem_filter.mp hq
  have hLt := mem_range.mp hRange
  have hPos : 0 < q := Nat.pos_of_ne_zero (fun h => hUnit (h ▸ dvd_zero p))
  have hPower : p ∣ p^s := by
    simpa only [pow_one] using (pow_dvd_pow p (show 1 ≤ s by omega))
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
  intro hDiv
  have hOther := Nat.dvd_sub hPower hDiv
  rw [show p^s-(p^s-q)=q by omega] at hOther
  exact hUnit hOther

theorem unit_cofactors_card {p s : ℕ} (hp : p.Prime) (hs : 0 < s) :
    (unitCofactors p s).card = p^(s-1)*(p-1) := by
  rw [← Nat.totient_prime_pow hp hs,Nat.totient_eq_card_coprime]
  apply congrArg Finset.card
  ext q
  simp only [unitCofactors,mem_filter, Nat.coprime_pow_left_iff hs p q, hp.coprime_iff_not_dvd]

/-- At the middle threshold, reflection bijects the passing and failing cofactors. -/
theorem exactly_half_of_unit_cofactors {p s e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hOdd : Odd p) (hs : s+1=2*e) :
    2*(sufficientCofactors p s e).card = p^(s-1)*(p-1) := by
  let good := sufficientCofactors p s e
  let bad := (unitCofactors p s).filter (fun q => ¬e ≤ padicValNat p q.centralBinom)
  have hPos : 0 < s := by omega
  have hInvol (q : ℕ) (hq : q ∈ unitCofactors p s) : p^s-(p^s-q)=q := by
    have hLt := mem_range.mp (mem_filter.mp hq).1
    omega
  have hStatus (q : ℕ) (hq : q ∈ unitCofactors p s) :
      (e ≤ padicValNat p q.centralBinom) ↔ ¬e ≤ padicValNat p (p^s-q).centralBinom := by
    obtain ⟨hRange,hUnit⟩ := mem_filter.mp hq
    have hBalance := reflected_cofactor_valuations hp hp3 hOdd (mem_range.mp hRange) hUnit
    omega
  have hEq : good.card=bad.card := by
    refine card_nbij (fun q => p^s-q) ?_ ?_ ?_
    · intro q hq
      obtain ⟨hQ,hPass⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨reflection_mem_units hPos hQ,(hStatus q hQ).mp hPass⟩
    · intro q hq r hr hSame
      have hQ := (mem_filter.mp hq).1
      have hR := (mem_filter.mp hr).1
      exact (hInvol q hQ).symm.trans ((congrArg (fun t => p^s-t) hSame).trans (hInvol r hR))
    · intro q hq
      obtain ⟨hQ,hFail⟩ := mem_filter.mp hq
      have hOther := reflection_mem_units hPos hQ
      have hPass := (hStatus (p^s-q) hOther).mpr (by simpa only [hInvol q hQ] using hFail)
      exact ⟨_,mem_filter.mpr ⟨hOther,hPass⟩,hInvol q hQ⟩
  have hTotal : good.card+bad.card=(unitCofactors p s).card :=
    card_filter_add_card_filter_not (s := unitCofactors p s)
      (fun q => e ≤ padicValNat p q.centralBinom)
  rw [unit_cofactors_card hp hPos] at hTotal
  change 2*good.card = _
  omega

#print axioms unit_cofactors_card
#print axioms exactly_half_of_unit_cofactors

end Erdos396ReflectedCarries
