import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! Exact odd-prime valuations of p^e+1 using the order of p modulo q. -/

namespace Erdos1052RepeatedValuation

noncomputable def halfOrder (q p : ℕ) : ℕ := orderOf (p : ZMod q)/2

private theorem add_one_dvd_iff {q p e : ℕ} :
    q ∣ p^e+1 ↔ (p : ZMod q)^e = -1 := by
  rw [← ZMod.natCast_eq_zero_iff (p^e+1) q, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  exact add_eq_zero_iff_eq_neg

private theorem minus_one_ne_one {q : ℕ} (large : 2 < q) : (-1 : ZMod q) ≠ 1 := by
  intro eq
  have two : (2 : ZMod q) = 0 := by
    have h := congrArg (fun x : ZMod q => x+1) eq
    norm_num at h ⊢
    linear_combination -h
  exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) large)
    ((ZMod.natCast_eq_zero_iff 2 q).mp two)

private theorem half_order_lt {q p : ℕ} (prime : q.Prime) (cop : ¬q ∣ p) :
    halfOrder q p < q := by
  let : Fact q.Prime := ⟨prime⟩
  have pn : (p : ZMod q) ≠ 0 := fun z => cop ((ZMod.natCast_eq_zero_iff p q).mp z)
  have d := ZMod.orderOf_dvd_card_sub_one pn
  have le := Nat.le_of_dvd (by have := prime.two_le; omega : 0 < q-1) d
  exact (Nat.div_le_self _ _).trans_lt
    (le.trans_lt (Nat.sub_lt prime.pos (by decide)))

private theorem twice_half_order {q p : ℕ} (even : Even (orderOf (p : ZMod q))) :
    orderOf (p : ZMod q) = 2*halfOrder q p := by
  obtain ⟨k,hk⟩ := even
  unfold halfOrder
  omega

private theorem base_charge {q p : ℕ} (prime : q.Prime) (cop : ¬q ∣ p)
    (even : Even (orderOf (p : ZMod q))) :
    0 < halfOrder q p ∧ q ∣ p^halfOrder q p+1 := by
  let : Fact q.Prime := ⟨prime⟩
  have pn : (p : ZMod q) ≠ 0 := fun z => cop ((ZMod.natCast_eq_zero_iff p q).mp z)
  have d := ZMod.orderOf_dvd_card_sub_one pn
  have positive : 0 < orderOf (p : ZMod q) := by
    by_contra! h
    have zero : orderOf (p : ZMod q) = 0 := by omega
    have impossible : q-1 = 0 := Nat.zero_dvd.mp (zero ▸ d)
    have := prime.two_le
    omega
  have rel := twice_half_order even
  have hn : 0 < halfOrder q p := by omega
  refine ⟨hn,add_one_dvd_iff.mpr ?_⟩
  have sq : ((p : ZMod q)^halfOrder q p)^2 = 1 := by
    rw [← pow_mul,mul_comm (halfOrder q p) 2,← rel,pow_orderOf_eq_one]
  have notOne : (p : ZMod q)^halfOrder q p ≠ 1 := by
    intro h
    have div := orderOf_dvd_iff_pow_eq_one.mpr h
    have le := Nat.le_of_dvd hn div
    omega
  exact (sq_eq_one_iff.mp sq).resolve_left notOne

/-- An odd prime is supplied precisely at the odd multiples of the half-order. -/
theorem supplies_iff {q p e : ℕ} (prime : q.Prime) (odd : q ≠ 2) (cop : ¬q ∣ p) :
    q ∣ p^e+1 ↔ Even (orderOf (p : ZMod q)) ∧ ∃ k : ℕ, Odd k ∧ e=halfOrder q p*k := by
  let : Fact q.Prime := ⟨prime⟩
  have qlarge : 2 < q := lt_of_le_of_ne prime.two_le (Ne.symm odd)
  constructor
  · intro div
    let d := orderOf (p : ZMod q)
    have powE := add_one_dvd_iff.mp div
    have twice : (p : ZMod q)^(2*e) = 1 := by
      rw [mul_comm 2 e,pow_mul,powE]
      norm_num
    obtain ⟨k,eq⟩ := (orderOf_dvd_iff_pow_eq_one.mpr twice : d ∣ 2*e)
    change 2*e = d*k at eq
    have notD : ¬ d ∣ e := by
      intro de
      exact (minus_one_ne_one qlarge) (powE.symm.trans (orderOf_dvd_iff_pow_eq_one.mp de))
    have notEven : ¬ Even k := by
      rintro ⟨t,kt⟩
      apply notD
      refine ⟨t,?_⟩
      rw [kt,mul_add] at eq
      omega
    have ok : Odd k := Nat.not_even_iff_odd.mp notEven
    have even : Even d := (Nat.even_mul.mp (eq ▸ (even_iff_two_dvd.mpr (dvd_mul_right 2 e)))).resolve_right notEven
    refine ⟨even,k,ok,?_⟩
    have hd : d=2*halfOrder q p := twice_half_order even
    rw [hd,mul_assoc] at eq
    omega
  · rintro ⟨even,k,ok,eq⟩
    have first := add_one_dvd_iff.mp (base_charge prime cop even).2
    apply add_one_dvd_iff.mpr
    rw [eq,pow_mul,first,ok.neg_one_pow]

theorem base_of_supply {q p e : ℕ} (prime : q.Prime) (odd : q ≠ 2)
    (cop : ¬q ∣ p) (div : q ∣ p^e+1) :
    0 < halfOrder q p ∧ q ∣ p^halfOrder q p+1 :=
  base_charge prime cop ((supplies_iff prime odd cop).mp div).1

/-- A prime congruent to 3 modulo 4 receives no supply from an even exponent. -/
theorem no_even_supply {q p e : ℕ} (prime : q.Prime) (residue : q % 4 = 3)
    (cop : ¬q ∣ p) (even : Even e) : ¬q ∣ p^e+1 := by
  intro div
  let : Fact q.Prime := ⟨prime⟩
  obtain ⟨ordEven,k,ok,eq⟩ := (supplies_iff prime (by omega : q ≠ 2) cop).mp div
  have hEven : Even (halfOrder q p) := (Nat.even_mul.mp (eq ▸ even)).resolve_right
    (Nat.not_even_iff_odd.mpr ok)
  obtain ⟨u,hu⟩ := hEven
  have rel := twice_half_order ordEven
  have four : 4 ∣ orderOf (p : ZMod q) := ⟨u,by rw [rel,hu]; omega⟩
  have pn : (p : ZMod q) ≠ 0 := fun h => cop ((ZMod.natCast_eq_zero_iff p q).mp h)
  have four' := Nat.dvd_iff_mod_eq_zero.mp (four.trans (ZMod.orderOf_dvd_card_sub_one pn))
  omega

/-- The valuation is the first contribution plus the valuation of the exponent. -/
theorem supply_valuation {q p e : ℕ} (prime : q.Prime) (odd : q ≠ 2)
    (cop : ¬q ∣ p) (div : q ∣ p^e+1) :
    (p^e+1).factorization q =
      (p^halfOrder q p+1).factorization q + e.factorization q := by
  let : Fact q.Prime := ⟨prime⟩
  obtain ⟨even,k,ok,eq⟩ := (supplies_iff prime odd cop).mp div
  have first := base_charge prime cop even
  have powND : ¬q ∣ p^halfOrder q p := fun d => cop (prime.dvd_of_dvd_pow d)
  have validity := padicValNat.pow_add_pow (prime.odd_of_ne_two odd) first.2 powND ok
  simp only [one_pow] at validity
  have noHalf : ¬q ∣ halfOrder q p := Nat.not_dvd_of_pos_of_lt first.1 (half_order_lt prime cop)
  have eqExp : e.factorization q = k.factorization q := by
    rw [eq,Nat.factorization_mul first.1.ne' (Odd.pos ok).ne',Finsupp.add_apply]
    rw [Nat.factorization_eq_zero_of_not_dvd noHalf,zero_add]
  rw [eqExp,eq,pow_mul]
  simpa only [Nat.factorization_def _ prime] using validity

theorem fermat_base_charge {q p e : ℕ} (prime : q.Prime) (odd : q≠2) (large : 1<p)
    (cop : ¬q∣p) (div : q∣p^e+1) :
    (p^(q-1)-1).factorization q = (p^halfOrder q p+1).factorization q := by
  let : Fact q.Prime := ⟨prime⟩
  let d := halfOrder q p
  have half := base_of_supply prime odd cop div
  have pd : 1 < p^d := one_lt_pow' large half.1.ne'
  have even := ((supplies_iff prime odd cop).mp div).1
  have order := twice_half_order even
  have pn : (p : ZMod q)≠0 := fun hz => cop ((ZMod.natCast_eq_zero_iff p q).mp hz)
  obtain ⟨k,form⟩ := ZMod.orderOf_dvd_card_sub_one pn
  rw [order] at form
  change q-1 = 2*d*k at form
  have kn : k≠0 := by
    rintro rfl
    have := prime.two_le
    simp at form
    omega
  have kd : k∣q-1 := ⟨2*d,form.trans (Nat.mul_comm _ _)⟩
  have klt : k<q := by
    have pos : 0 < q-1 := by have := prime.two_le; omega
    exact (Nat.le_of_dvd pos kd).trans_lt (Nat.sub_lt prime.pos (by decide))
  have kv : k.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero kn) klt)
  have big : 1 < p^(2*d) := one_lt_pow' large (by have := half.1; change 0 < d at this; omega)
  have zero : q∣p^(2*d)-1 := by
    apply (ZMod.natCast_eq_zero_iff _ q).mp
    rw [Nat.cast_sub big.le,Nat.cast_pow,Nat.cast_one]
    change (p : ZMod q)^(2*halfOrder q p)-1=0
    rw [← order,pow_orderOf_eq_one,sub_self]
  have nd : ¬q∣p^(2*d) := fun hp => cop (prime.dvd_of_dvd_pow hp)
  have lift := padicValNat.pow_sub_pow (prime.odd_of_ne_two odd) big zero nd kn
  simp only [← Nat.factorization_def _ prime,one_pow,kv,add_zero] at lift
  have pm : ¬q∣p^d-1 := by
    intro div'
    have eq := (ZMod.natCast_eq_zero_iff _ q).mpr div'
    rw [Nat.cast_sub pd.le,Nat.cast_pow,Nat.cast_one] at eq
    have neg := add_one_dvd_iff.mp half.2
    change (p : ZMod q)^d = -1 at neg
    rw [neg] at eq
    exact minus_one_ne_one (lt_of_le_of_ne prime.two_le (Ne.symm odd)) (sub_eq_zero.mp eq)
  have factor : p^(2*d)-1=(p^d-1)*(p^d+1) := by
    rw [mul_comm 2 d,pow_mul]
    simpa only [one_pow,mul_comm] using Nat.pow_two_sub_pow_two (p^d) 1
  have fb : (p^(2*d)-1).factorization q=(p^d+1).factorization q := by
    rw [factor,Nat.factorization_mul (by omega : p^d-1≠0) (Nat.succ_ne_zero _),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd pm,zero_add]
  rw [form,pow_mul,lift,fb]

/-- The base term can be evaluated at the universal exponent q-1. -/
theorem fermat_supply_valuation {q p e : ℕ} (prime : q.Prime) (odd : q≠2) (large : 1<p)
    (cop : ¬q∣p) (div : q∣p^e+1) :
    (p^e+1).factorization q =
      (p^(q-1)-1).factorization q + e.factorization q := by
  rw [fermat_base_charge prime odd large cop div]
  exact supply_valuation prime odd cop div

end Erdos1052RepeatedValuation

#print axioms Erdos1052RepeatedValuation.supplies_iff
#print axioms Erdos1052RepeatedValuation.supply_valuation
#print axioms Erdos1052RepeatedValuation.no_even_supply
#print axioms Erdos1052RepeatedValuation.fermat_base_charge
#print axioms Erdos1052RepeatedValuation.fermat_supply_valuation
