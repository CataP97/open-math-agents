import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
import Mathlib.NumberTheory.Multiplicity

/-! Prime-power stages for the odd-exponent supplier of 3 in Erdős #1052. -/

namespace Erdos1052OddSupplierStages

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (dvd_two_mul_of_src cop2)

private theorem odd_quotient_dvd {q d e : ℕ} (he : Odd e) (hdiv : d ∣ e) :
    q ^ d + 1 ∣ 1 + q ^ e := by
  obtain ⟨k, hk⟩ := hdiv
  have hko : Odd k := (Nat.odd_mul.mp (hk ▸ he)).2
  have h := Odd.nat_add_dvd_pow_add_pow (q ^ d) 1 hko
  rw [one_pow, ← pow_mul, ← hk] at h
  simpa only [Nat.add_comm 1] using h

private theorem order_of_stage
    {q d r j : ℕ} (hd : d.Prime) (hdo : Odd d) (hr : r.Prime)
    (hnew : r ∣ q ^ (d ^ (j + 1)) + 1) (hold : ¬ r ∣ q ^ (d ^ j) + 1) :
    orderOf (-(q : ZMod r)) = d ^ (j + 1) := by
  let : Fact d.Prime := ⟨hd⟩
  let : Fact r.Prime := ⟨hr⟩
  have hnewZ := (ZMod.natCast_eq_zero_iff _ _).mpr hnew
  have holdZ : ¬ ((q ^ (d ^ j) + 1 : ℕ) : ZMod r) = 0 :=
    fun h => hold ((ZMod.natCast_eq_zero_iff _ _).mp h)
  push_cast at hnewZ holdZ
  apply orderOf_eq_prime_pow
  · rw [(hdo.pow).neg_pow]
    intro h
    exact holdZ (by rw [neg_eq_iff_eq_neg.mp h, neg_add_cancel])
  · rw [(hdo.pow).neg_pow]
    exact neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_left hnewZ)

/-- If d does not divide q+1, stage j+1 has a fresh residue-2 prime whose
multiplicative order distinguishes it from every other stage. -/
theorem primitive_residue_two_stage
    {q d : ℕ} (hq : q.Prime) (hqo : Odd q) (hq3 : q % 3 = 2)
    (hd : d.Prime) (hdo : Odd d) (hd3 : d % 3 = 2) (hdnot : ¬ d ∣ q + 1) (j : ℕ) :
    ∃ r, r.Prime ∧ r ≠ 2 ∧ r ≠ q ∧ r % 3 = 2 ∧
      r ∣ q ^ (d ^ (j + 1)) + 1 ∧ orderOf (-(q : ZMod r)) = d ^ (j + 1) := by
  let : Fact d.Prime := ⟨hd⟩
  let x := q ^ (d ^ j)
  obtain ⟨u, hu, huMod⟩ := exists_quot_mod (z := x) hdo
  have hq6 : q % 6 = 5 := by have := Nat.odd_iff.mp hqo; omega
  have hqZ : (q : ZMod 6) = -1 :=
    ((ZMod.natCast_eq_natCast_iff' q 5 6).mpr (by simpa using hq6)).trans (by decide)
  have hx6 : 6 ∣ x + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp only [x, Nat.cast_add, Nat.cast_pow, Nat.cast_one, hqZ,
      (hdo.pow).neg_pow, one_pow, neg_add_cancel]
  have hu6 : u % 6 = 5 := by
    have hm := Nat.ModEq.of_dvd hx6 (show u ≡ d [MOD x + 1] from huMod)
    have hd6 : d % 6 = 5 := by have := Nat.odd_iff.mp hdo; omega
    change u % 6 = d % 6 at hm
    exact hm.trans hd6
  have hu3 : u % 3 = 2 := by omega
  obtain ⟨r, hr, hru, hr3⟩ := exists_prime_mod3 u hu3
  have hr2 : r ≠ 2 := by
    intro h
    have := Nat.mod_eq_zero_of_dvd (h ▸ hru : 2 ∣ u)
    omega
  have hdx : ¬ d ∣ x + 1 := by
    intro hdiv
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    simp only [x, Nat.cast_add, Nat.cast_pow, Nat.cast_one, ZMod.pow_card_pow] at hz
    exact hdnot ((ZMod.natCast_eq_zero_iff (q + 1) d).mp (by exact_mod_cast hz))
  have hOld : ¬ r ∣ q ^ (d ^ j) + 1 := by
    intro ho
    have hm := Nat.ModEq.of_dvd (show r ∣ x + 1 from ho) (show u ≡ d [MOD x + 1] from huMod)
    change u % r = d % r at hm
    rw [Nat.mod_eq_zero_of_dvd hru] at hm
    have hrd : r ∣ d := Nat.dvd_iff_mod_eq_zero.mpr hm.symm
    have hre := (Nat.prime_dvd_prime_iff_eq hr hd).mp hrd
    exact hdx (hre ▸ ho)
  have hNew : r ∣ q ^ (d ^ (j + 1)) + 1 := by
    rw [pow_succ d j, pow_mul]
    change r ∣ x ^ d + 1
    rw [Nat.add_comm, hu]
    exact dvd_mul_of_dvd_right hru _
  have hrq : r ≠ q := by
    intro he
    subst r
    have hz : q ∣ q ^ (d ^ (j + 1)) := dvd_pow_self _ (pow_ne_zero _ hd.ne_zero)
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right hz).mpr hNew)
  exact ⟨r, hr, hr2, hrq, hr3, hNew, order_of_stage hd hdo hr hNew hOld⟩

/-- A residue-2 prime from the odd component of q is repeated, because q is
the unique residue-2 prime with odd exponent. -/
theorem repeated_of_odd_supplier_component
    {n q r : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hq : q ∈ n.primeFactors)
    (hUnique : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = q)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ q) (hr3 : r % 3 = 2)
    (hdiv : r ∣ 1 + q ^ n.factorization q) :
    r ∈ S := by
  have hrn := (cop2 hr hr2).dvd_of_dvd_mul_left (dvd_two_mul_of_src h hq hdiv)
  have hrF := Nat.mem_primeFactors.mpr ⟨hr, hrn, h.2.ne'⟩
  have hrPos := hr.factorization_pos_of_dvd h.2.ne' hrn
  have hnot : n.factorization r ≠ 1 := fun he => hrq (hUnique r hrF hr3 (by omega))
  exact (hS r).mpr ⟨hr, hr2, (hr.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩

/-- If the exponent prime d already divides q+1, its valuation cost enters
the same component by LTE. -/
theorem exponent_valuation_charged_to_repeated_prime
    {n q d : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors)
    (he : Odd (n.factorization q)) (hd : d.Prime) (hd2 : d ≠ 2) (hdq : d ≠ q)
    (hbase : d ∣ q + 1) :
    padicValNat d (q + 1) + padicValNat d (n.factorization q) ≤ n.factorization d := by
  let : Fact d.Prime := ⟨hd⟩
  have hdNot : ¬ d ∣ q := fun hdv =>
    hdq ((Nat.prime_dvd_prime_iff_eq hd (Nat.prime_of_mem_primeFactors hq)).mp hdv)
  have hval := padicValNat.pow_add_pow (x := q) (y := 1) (hd.odd_of_ne_two hd2) hbase hdNot he
  rw [one_pow] at hval
  rw [← hval, ← Nat.factorization_def _ hd]
  let k := (q ^ n.factorization q + 1).factorization d
  have hpow : d ^ k ∣ 1 + q ^ n.factorization q := by
    rw [add_comm]
    exact (hd.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr le_rfl
  have hdvd2 := dvd_two_mul_of_src h hq hpow
  have hdvd := ((cop2 hd hd2).pow_left k).dvd_of_dvd_mul_left hdvd2
  exact (hd.pow_dvd_iff_le_factorization h.2.ne').mp hdvd

set_option maxHeartbeats 1500000 in
/-- Charge each residue-2 exponent prime that divides q+1 once. Charge each
other residue-2 exponent prime as many times as its multiplicity. -/
theorem repeated_support_bounds_exponent_stages
    {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (hq3 : q % 3 = 2)
    (he : Odd (n.factorization q))
    (hUnique : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = q) :
    (∑ d ∈ (n.factorization q).primeFactors.filter (fun d => d % 3 = 2),
      (if d ∣ q + 1 then 1 else (n.factorization q).factorization d)) ≤
      (S.filter (fun r => r ≠ q ∧ r % 3 = 2)).card ∧
    (∏ d ∈ (n.factorization q).primeFactors.filter (fun d => d % 3 = 2),
      (if d ∣ q + 1 then d else d ^ (∑ j ∈ Finset.range ((n.factorization q).factorization d), (j + 1)))) ≤
      ∏ r ∈ S.filter (fun r => r ≠ q ∧ r % 3 = 2), r := by
  classical
  let e := n.factorization q
  let D := e.primeFactors.filter (fun d => d % 3 = 2)
  let count (d : ℕ) : ℕ := if d ∣ q + 1 then 1 else e.factorization d
  let U := D.sigma (fun d => Finset.range (count d))
  let T := S.filter (fun r => r ≠ q ∧ r % 3 = 2)
  let order (u : U) : ℕ := if u.val.1 ∣ q + 1 then 1 else u.val.1 ^ (u.val.2 + 1)
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqo := hqp.odd_of_ne_two hq2
  have hD (d : ℕ) (hd : d ∈ D) : d.Prime ∧ d ∣ e ∧ Odd d ∧ d % 3 = 2 := by
    obtain ⟨hdf, h3⟩ := Finset.mem_filter.mp hd
    obtain ⟨hdp, hdv, _⟩ := Nat.mem_primeFactors.mp hdf
    have hd2 : d ≠ 2 := fun hh => (Nat.not_even_iff_odd.mpr he) (even_iff_two_dvd.mpr (hh ▸ hdv))
    exact ⟨hdp, hdv, hdp.odd_of_ne_two hd2, h3⟩
  have hwitness : ∀ u : U, ∃ r ∈ T, orderOf (-(q : ZMod r)) = order u ∧
      (u.val.1 ∣ q + 1 → r = u.val.1) := by
    rintro ⟨⟨d, j⟩, hu⟩
    have hDom := Finset.mem_sigma.mp hu
    obtain ⟨hdp, hde, hdo, hd3⟩ := hD d hDom.1
    have hd2 : d ≠ 2 := fun hd2 => (Nat.not_even_iff_odd.mpr hdo) (hd2 ▸ (by decide : Even (2 : ℕ)))
    by_cases hb : d ∣ q + 1
    · have hdq : d ≠ q := by
        intro heq
        subst d
        exact hqp.not_dvd_one ((Nat.dvd_add_iff_right dvd_rfl).mpr hb)
      have hdiv : d ∣ 1 + q ^ e :=
        hb.trans (by simpa only [pow_one] using odd_quotient_dvd (q := q) he (one_dvd e))
      have hdS := repeated_of_odd_supplier_component h hS hq hUnique hdp hd2 hdq hd3 hdiv
      have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hb
      push_cast at hz
      have ho : orderOf (-(q : ZMod d)) = 1 := by
        rw [neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_left hz), orderOf_one]
      exact ⟨d, Finset.mem_filter.mpr ⟨hdS, hdq, hd3⟩, by simpa [order, hb] using ho, fun _ => rfl⟩
    · have hj : j < e.factorization d := by
        have hJ := Finset.mem_range.mp hDom.2
        simpa [count, hb] using hJ
      have he0 : e ≠ 0 := (Odd.pos he).ne'
      have hep : d ^ (j + 1) ∣ e :=
        (hdp.pow_dvd_iff_le_factorization he0).mpr (Nat.succ_le_of_lt hj)
      obtain ⟨r, hrp, hr2, hrq, hr3, hrd, hOrd⟩ := primitive_residue_two_stage hqp hqo hq3 hdp hdo hd3 hb j
      have hdiv := hrd.trans (odd_quotient_dvd (q := q) he hep)
      have hrS := repeated_of_odd_supplier_component h hS hq hUnique hrp hr2 hrq hr3 hdiv
      exact ⟨r, Finset.mem_filter.mpr ⟨hrS, hrq, hr3⟩, by simpa [order, hb] using hOrd,
        fun hb' => (hb hb').elim⟩
  choose select hselect using hwitness
  let into (u : U) : T := ⟨select u, (hselect u).1⟩
  have hinj : Function.Injective into := by
    rintro ⟨⟨d, j⟩, hu⟩ ⟨⟨d', j'⟩, hv⟩ hh
    let u : U := ⟨⟨d, j⟩, hu⟩
    let v : U := ⟨⟨d', j'⟩, hv⟩
    have hvu : select u = select v := congrArg Subtype.val hh
    have hOu := (hselect u).2.1
    rw [hvu] at hOu
    have hOrder := hOu.symm.trans (hselect v).2.1
    change (if d ∣ q + 1 then 1 else d ^ (j + 1)) =
      (if d' ∣ q + 1 then 1 else d' ^ (j' + 1)) at hOrder
    have hpu := (hD d (Finset.mem_sigma.mp hu).1).1
    have hpv := (hD d' (Finset.mem_sigma.mp hv).1).1
    have heq : d = d' ∧ j = j' := by
      by_cases hd : d ∣ q + 1
      · by_cases hd' : d' ∣ q + 1
        · have hdu := (hselect u).2.2 hd
          have hdv := (hselect v).2.2 hd'
          have hj := Finset.mem_range.mp (Finset.mem_sigma.mp hu).2
          have hj' := Finset.mem_range.mp (Finset.mem_sigma.mp hv).2
          simp only [count, if_pos hd] at hj
          simp only [count, if_pos hd'] at hj'
          exact ⟨hdu.symm.trans (hvu.trans hdv), by omega⟩
        · simp only [if_pos hd, if_neg hd'] at hOrder
          exact ((one_lt_pow₀ hpv.one_lt (Nat.succ_ne_zero _)).ne hOrder).elim
      · by_cases hd' : d' ∣ q + 1
        · simp only [if_neg hd, if_pos hd'] at hOrder
          exact ((one_lt_pow₀ hpu.one_lt (Nat.succ_ne_zero _)).ne hOrder.symm).elim
        · simp only [if_neg hd, if_neg hd'] at hOrder
          have hdvd : d ∣ d' ^ (j' + 1) := hOrder ▸ dvd_pow_self d (Nat.succ_ne_zero _)
          have hdEq := (Nat.prime_dvd_prime_iff_eq hpu hpv).mp (hpu.dvd_of_dvd_pow hdvd)
          subst d'
          have hjEq := Nat.pow_right_injective hpu.two_le hOrder
          exact ⟨rfl, by omega⟩
    obtain ⟨heq, hj⟩ := heq
    subst d'
    subst j'
    rfl
  refine ⟨?_, ?_⟩
  · have hcard := Fintype.card_le_of_injective into hinj
    simpa [U, D, count, T, e, Finset.card_sigma] using hcard
  let weight (u : Sigma fun _ : ℕ => ℕ) : ℕ := if u.1 ∣ q + 1 then u.1 else u.1 ^ (u.2 + 1)
  have hweight (u : U) : weight u.val ≤ select u := by
    by_cases hb : u.val.1 ∣ q + 1
    · simp [weight, hb, (hselect u).2.2 hb]
    · have hd := (hD u.val.1 (Finset.mem_sigma.mp u.property).1).1
      have hr := ((hS (select u)).mp (Finset.mem_filter.mp (hselect u).1).1).1
      let : Fact (Nat.Prime (select u)) := ⟨hr⟩
      have hOrd := (hselect u).2.1
      simp only [order, if_neg hb] at hOrd
      have hz : -(q : ZMod (select u)) ≠ 0 := by
        intro hz
        rw [hz, orderOf_zero] at hOrd
        exact (pow_ne_zero _ hd.ne_zero) hOrd.symm
      have hv := hOrd ▸ ZMod.orderOf_dvd_card_sub_one hz
      have hle := Nat.le_of_dvd (by have := hr.two_le; omega : 0 < select u - 1) hv
      simp only [weight, if_neg hb]
      omega
  have hprod : (∏ u : U, weight u.val) ≤ ∏ r ∈ T, r := by
    have hs : Function.Injective select := fun u v h => hinj (Subtype.ext h)
    calc
      _ ≤ ∏ u : U, select u :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun u _ => hweight u)
      _ = ∏ r ∈ Finset.univ.image select, r :=
        (Finset.prod_image (s := Finset.univ) (f := fun r : ℕ => r) hs.injOn).symm
      _ ≤ ∏ r ∈ T, r := by
        apply Finset.prod_le_prod_of_subset_of_one_le'
        · intro r hr
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hr
          exact (hselect u).1
        · intro r hr _
          exact ((hS r).mp (Finset.mem_filter.mp hr).1).1.pos
  change (∏ d ∈ D, (if d ∣ q + 1 then d else d ^ (∑ j ∈ Finset.range (e.factorization d), (j + 1)))) ≤
    ∏ r ∈ T, r
  calc
    _ = ∏ u ∈ U, weight u := by
      rw [Finset.prod_sigma]
      apply Finset.prod_congr rfl
      intro d hd
      by_cases hb : d ∣ q + 1
      · simp [count, weight, hb]
      · simp [count, weight, hb, Finset.prod_pow_eq_pow_sum]
    _ = ∏ u : U, weight u.val := (Finset.prod_coe_sort _ _).symm
    _ ≤ _ := hprod

#print axioms repeated_support_bounds_exponent_stages

#print axioms primitive_residue_two_stage
#print axioms repeated_of_odd_supplier_component
#print axioms exponent_valuation_charged_to_repeated_prime

end Erdos1052OddSupplierStages
