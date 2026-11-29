import Mathlib

/-! A prime not dividing the index occurs in one cyclotomic value with its whole valuation. -/

namespace Erdos396CyclotomicPowers

open Finset Polynomial

noncomputable def cyclotomicValue (x d : ℕ) : ℕ :=
  ((cyclotomic d ℤ).eval (x : ℤ)).natAbs

theorem prod_cyclotomicValue {x e : ℕ} (hx : 1 < x) (he : 0 < e) :
    ∏ d ∈ e.divisors, cyclotomicValue x d = x^e-1 := by
  have hb : 1 ≤ x^e := (Nat.one_lt_pow_iff he.ne').mpr hx |>.le
  have h := congrArg (fun f : ℤ[X] => f.eval (x : ℤ)) (prod_cyclotomic_eq_X_pow_sub_one he ℤ)
  change (eval (x : ℤ) (∏ d ∈ e.divisors, cyclotomic d ℤ)) = _ at h
  rw [eval_prod, eval_sub, eval_pow, eval_X, eval_one, ← Nat.cast_pow,
    ← Nat.cast_one, ← Nat.cast_sub hb] at h
  have ha := congrArg Int.natAbsHom h
  rw [map_prod] at ha
  simpa only [cyclotomicValue, Int.natAbsHom_apply, Int.natAbs_natCast] using ha

private theorem cyclotomicValue_ne_zero {x e d : ℕ} (hx : 1 < x) (he : 0 < e)
    (hd : d∈e.divisors) : cyclotomicValue x d ≠ 0 := by
  intro hz
  have hh := dvd_prod_of_mem (cyclotomicValue x) hd
  rw [hz, prod_cyclotomicValue hx he, zero_dvd_iff] at hh
  exact (Nat.sub_ne_zero_of_lt ((Nat.one_lt_pow_iff he.ne').mpr hx)) hh

private theorem prime_order_of_dvd_value {x d p : ℕ} (hp : p.Prime)
    (hpd : ¬ p∣d) (h : p∣cyclotomicValue x d) :
    IsPrimitiveRoot (x : ZMod p) d := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (d : ZMod p) := ⟨fun h0 => hpd ((ZMod.natCast_eq_zero_iff d p).mp h0)⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((cyclotomic d ℤ).eval (x : ℤ)) p).mpr
    (Int.natCast_dvd.mpr h)
  apply isRoot_cyclotomic_iff.mp
  rw [IsRoot.def, ← map_cyclotomic_int, eval_map, ← Int.cast_natCast]
  change eval₂ (Int.castRingHom (ZMod p)) ((Int.castRingHom (ZMod p)) (x : ℤ))
    (cyclotomic d ℤ) = 0
  rw [eval₂_hom]
  exact hz

theorem cyclotomic_prime_power {x e p : ℕ} (hx : 1 < x) (he : 0 < e)
    (hp : p.Prime) (hpe : ¬ p∣e) (hpx : p∣x^e-1) :
    ∃ d∈e.divisors, d∣p-1 ∧
      (x^e-1).factorization p = (cyclotomicValue x d).factorization p ∧
      p^((x^e-1).factorization p) ∣ cyclotomicValue x d := by
  classical
  have hprod := prod_cyclotomicValue hx he
  have hpos (d : ℕ) (hd : d∈e.divisors) : cyclotomicValue x d ≠ 0 :=
    cyclotomicValue_ne_zero hx he hd
  obtain ⟨d, hd, hdiv⟩ := (hp.prime.dvd_finsetProd_iff (cyclotomicValue x)).mp
    (hprod.symm ▸ hpx)
  have prim (j : ℕ) (hj : j∈e.divisors) (hjp : p∣cyclotomicValue x j) :
      IsPrimitiveRoot (x : ZMod p) j :=
    prime_order_of_dvd_value hp
      (fun h => hpe (h.trans (Nat.mem_divisors.mp hj).1)) hjp
  have hdOrder := prim d hd hdiv
  have hv : (x^e-1).factorization p = (cyclotomicValue x d).factorization p := by
    rw [← hprod, Nat.factorization_prod_apply hpos]
    apply sum_eq_single_of_mem d hd
    intro j hj hne
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    exact hne ((prim j hj h).unique hdOrder)
  let : Fact p.Prime := ⟨hp⟩
  have hx0 : (x : ZMod p) ≠ 0 := by
    intro h0
    have hpow := hdOrder.pow_eq_one
    rw [h0, zero_pow (Nat.pos_of_mem_divisors hd).ne'] at hpow
    exact zero_ne_one hpow
  refine ⟨d, hd, ?_, hv, ?_⟩
  · rw [hdOrder.eq_orderOf]
    exact ZMod.orderOf_dvd_card_sub_one hx0
  · rw [hv]
    exact (hp.pow_dvd_iff_le_factorization (hpos d hd)).mpr le_rfl

theorem cyclotomic_prime_power_margin {x e p r : ℕ} (hx : 1 < x) (he : 0 < e)
    (hp : p.Prime) (hpe : ¬ p∣e) (hpx : p∣x^e-1)
    (hsize : ∀ d∈e.divisors, (cyclotomicValue x d)^r ≤ x^e-1) :
    (p^((x^e-1).factorization p))^r ≤ x^e-1 := by
  obtain ⟨d, hd, _, _, hdiv⟩ := cyclotomic_prime_power hx he hp hpe hpx
  have h0 := cyclotomicValue_ne_zero hx he hd
  exact (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdiv) r).trans (hsize d hd)

#print axioms prod_cyclotomicValue
#print axioms cyclotomic_prime_power
#print axioms cyclotomic_prime_power_margin

end Erdos396CyclotomicPowers
