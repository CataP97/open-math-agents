import HalfOrder

/-! Exactly q-1 residue classes can have a base charge at least k.
Reduction modulo q and an explicit power lift give inverse maps. -/

namespace Erdos1052RepeatedValuation

open Finset

def fermatRoots (q k : ℕ) : Finset ℕ :=
  (range (q^k)).filter (fun a => a^(q-1) ≡ 1 [MOD q^k])

private theorem root_coprime {q k a : ℕ} (prime : q.Prime) (hk : 0 < k)
    (ha : a∈fermatRoots q k) : ¬q∣a := by
  let : Fact q.Prime := ⟨prime⟩
  intro d
  have md := Nat.ModEq.of_dvd (dvd_pow_self q hk.ne') (mem_filter.mp ha).2
  have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr md
  rw [Nat.cast_pow,Nat.cast_one,(ZMod.natCast_eq_zero_iff _ _).mpr d,
    zero_pow (by have := prime.two_le; omega : q-1≠0)] at eq
  exact zero_ne_one eq

private theorem projection_into {q k : ℕ} (prime : q.Prime) (hk : 0 < k) :
    Set.MapsTo (fun a => a%q) (↑(fermatRoots q k) : Set ℕ) ↑(Ico 1 q) := by
  intro a ha
  have lo : a%q ≠ 0 := fun z => root_coprime prime hk ha (Nat.dvd_of_mod_eq_zero z)
  change a%q ∈ Ico 1 q
  exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero lo,Nat.mod_lt _ prime.pos⟩

theorem residue_projection_inj {q k : ℕ} (prime : q.Prime) (odd : q≠2) (hk : 0 < k) :
    Set.InjOn (fun a => a%q) (↑(fermatRoots q k) : Set ℕ) := by
  have ord (a b : ℕ) (ha : a∈fermatRoots q k) (hb : b∈fermatRoots q k)
      (same : a%q=b%q) (lt : a<b) : False := by
    let : Fact q.Prime := ⟨prime⟩
    have epos : 0 < q-1 := by have := prime.two_le; omega
    have md : a ≡ b [MOD q] := same
    have d := (Nat.modEq_iff_dvd' lt.le).mp md
    have lifts : a^(q-1) ≡ b^(q-1) [MOD q^k] :=
      (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    have order := Nat.pow_lt_pow_left lt epos.ne'
    have dif := (Nat.modEq_iff_dvd' order.le).mp lifts
    have hq : (q-1).factorization q=0 := Nat.factorization_eq_zero_of_not_dvd
      (Nat.not_dvd_of_pos_of_lt epos (Nat.sub_lt prime.pos (by decide)))
    have exactVal := padicValNat.pow_sub_pow (prime.odd_of_ne_two odd) lt d
      (root_coprime prime hk hb) epos.ne'
    simp only [← Nat.factorization_def _ prime,hq,add_zero] at exactVal
    have power : q^k∣b-a := by
      have high := (prime.pow_dvd_iff_le_factorization (by omega : b^(q-1)-a^(q-1)≠0)).mp dif
      rw [exactVal] at high
      exact (prime.pow_dvd_iff_le_factorization (by omega : b-a≠0)).mpr high
    have low := Nat.le_of_dvd (by omega : 0<b-a) power
    have cap := mem_range.mp (mem_filter.mp hb).1
    omega
  intro a ha b hb eq
  exact le_antisymm (le_of_not_gt (ord b a hb ha eq.symm))
    (le_of_not_gt (ord a b ha hb eq))

private theorem power_lift {q k a : ℕ} (prime : q.Prime) (odd : q≠2) (hk : 0 < k)
    (alo : 1≤a) (ahi : a<q) :
    a^(q^(k-1)*(q-1)) ≡ 1 [MOD q^k] := by
  by_cases ha : a=1
  · simpa [ha] using (Nat.ModEq.refl 1 : 1 ≡ 1 [MOD q^k])
  let : Fact q.Prime := ⟨prime⟩
  have aPos : 0 < a := by omega
  have aBig : 1 < a := lt_of_le_of_ne alo (Ne.symm ha)
  have ePos : 0 < q-1 := by have := prime.two_le; omega
  have notDiv : ¬q∣a := Nat.not_dvd_of_pos_of_lt aPos ahi
  have amod : (a:ZMod q)≠0 := fun z => notDiv ((ZMod.natCast_eq_zero_iff _ _).mp z)
  have flt : a^(q-1) ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).mp
    (by simpa only [Nat.cast_pow,Nat.cast_one] using ZMod.pow_card_sub_one_eq_one amod)
  have base : 1 < a^(q-1) := one_lt_pow' aBig ePos.ne'
  have first : q∣a^(q-1)-1 := (Nat.modEq_iff_dvd' base.le).mp flt.symm
  have nd : ¬q∣a^(q-1) := fun h => notDiv (prime.dvd_of_dvd_pow h)
  have eNZ : q^(k-1)≠0 := pow_ne_zero _ prime.ne_zero
  have lift := padicValNat.pow_sub_pow (prime.odd_of_ne_two odd) base first nd eNZ
  simp only [← Nat.factorization_def _ prime,one_pow,Nat.factorization_pow_self prime] at lift
  have firstCharge := prime.factorization_pos_of_dvd (by omega : a^(q-1)-1≠0) first
  have large := one_lt_pow' base eNZ
  have more : q^k∣(a^(q-1))^(q^(k-1))-1 := by
    apply (prime.pow_dvd_iff_le_factorization (by omega : (a^(q-1))^(q^(k-1))-1≠0)).mpr
    rw [lift]
    omega
  rw [mul_comm,pow_mul]
  exact ((Nat.modEq_iff_dvd' large.le).mpr more).symm

theorem residue_projection_surj {q k : ℕ} (prime : q.Prime) (odd : q≠2) (hk : 0 < k) :
    Set.SurjOn (fun a => a%q) (↑(fermatRoots q k) : Set ℕ) ↑(Ico 1 q) := by
  let : Fact q.Prime := ⟨prime⟩
  intro a ha
  obtain ⟨lo,hi⟩ := mem_Ico.mp ha
  let b := a^(q^(k-1))
  let c := b % q^k
  have md : c ≡ b [MOD q^k] := Nat.mod_modEq b _
  have into : c∈fermatRoots q k := by
    apply mem_filter.mpr
    constructor
    · exact mem_range.mpr (Nat.mod_lt _ (pow_pos prime.pos _))
    · apply (md.pow (q-1)).trans
      change (a^(q^(k-1)))^(q-1) ≡ 1 [MOD q^k]
      rw [← pow_mul]
      exact power_lift prime odd hk lo hi
  have cop : ¬q∣a := Nat.not_dvd_of_pos_of_lt (by omega) hi
  have pz : (a:ZMod q)≠0 := fun hz => cop ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  have flat := ZMod.pow_card_sub_one_eq_one pz
  have fp : (a:ZMod q)^q = a := by
    calc
      _ = (a:ZMod q)^((q-1)+1) := by rw [Nat.sub_add_cancel prime.one_lt.le]
      _ = _ := by rw [pow_succ,flat,one_mul]
  have step : a^q ≡ a [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).mp
    (by simpa only [Nat.cast_pow] using fp)
  have iterate (j : ℕ) : a^(q^j) ≡ a [MOD q] := by
    induction j with
    | zero => simpa using (Nat.ModEq.refl a : a ≡ a [MOD q])
    | succ j ih =>
      rw [pow_succ q j,pow_mul]
      exact (ih.pow q).trans step
  refine ⟨c,into,?_⟩
  exact Nat.mod_eq_of_modEq ((Nat.ModEq.of_dvd (dvd_pow_self q hk.ne') md).trans (iterate _)) hi

/-- There is exactly one high Fermat residue above each nonzero residue modulo q. -/
theorem fermat_roots_card {q k : ℕ} (prime : q.Prime) (odd : q≠2) (hk : 0 < k) :
    (fermatRoots q k).card = q-1 := by
  have bij : Set.BijOn (fun a => a%q) (↑(fermatRoots q k) : Set ℕ) ↑(Ico 1 q) :=
    ⟨projection_into prime hk,residue_projection_inj prime odd hk,residue_projection_surj prime odd hk⟩
  simpa only [Set.ncard_coe_finset,Nat.card_Ico] using bij.ncard_eq

theorem high_base_residue {q k p e : ℕ} (prime : q.Prime) (odd : q≠2)
    (big : 1 < p) (cop : ¬q∣p) (donates : q∣p^e+1)
    (large : k ≤ (p^halfOrder q p+1).factorization q) :
    p%q^k ∈ fermatRoots q k := by
  have epos : 0 < q-1 := by have := prime.two_le; omega
  have pos : 1 < p^(q-1) := one_lt_pow' big epos.ne'
  have v := fermat_base_charge prime odd big cop donates
  have upper : q^k ∣ p^(q-1)-1 := (prime.pow_dvd_iff_le_factorization (by omega)).mpr
    (v.symm ▸ large)
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos prime.pos k)),?_⟩
  have root := ((Nat.modEq_iff_dvd' pos.le).mpr upper).symm
  exact ((Nat.mod_modEq p (q^k)).pow (q-1)).trans root

end Erdos1052RepeatedValuation

#print axioms Erdos1052RepeatedValuation.residue_projection_inj
#print axioms Erdos1052RepeatedValuation.residue_projection_surj
#print axioms Erdos1052RepeatedValuation.fermat_roots_card
#print axioms Erdos1052RepeatedValuation.high_base_residue
