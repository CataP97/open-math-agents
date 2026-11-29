import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Dickson
import Mathlib.Tactic

open Polynomial IntermediateField UniqueFactorizationMonoid
open scoped IntermediateField

namespace Erdos396DicksonDegree

private theorem trace_degree {L : Type*} [Field L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] {z : L} (hz : z ≠ 0) (hgen : ℚ⟮z⟯ = ⊤)
    (σ : L →ₐ[ℚ] L) (hσ : σ z = z⁻¹) (hne : z⁻¹ ≠ z) :
    Module.finrank ℚ L = 2 * (minpoly ℚ (z + z⁻¹)).natDegree := by
  let t := z + z⁻¹
  let K := ℚ⟮t⟯
  let t' : K := ⟨t, subset_adjoin ℚ _ (Set.mem_singleton t)⟩
  let q : K[X] := C 1 * X ^ 2 + C (-t') * X + C 1
  have hq : q ≠ 0 := by
    have hd : q.natDegree = 2 := natDegree_quadratic one_ne_zero
    exact fun h ↦ by simp [h] at hd
  have hq_root : aeval z q = 0 := by
    simp only [q, map_add, map_mul, map_pow, aeval_C, aeval_X, map_one, one_mul,
      map_neg]
    change z ^ 2 + (-(z + z⁻¹)) * z + 1 = 0
    rw [neg_add, add_mul, neg_mul, neg_mul, inv_mul_cancel₀ hz]
    ring
  have hq_deg : q.natDegree ≤ 2 := natDegree_quadratic_le
  have hz_deg : (minpoly K z).natDegree ≤ 2 :=
    (natDegree_le_of_degree_le ((minpoly.degree_le_of_ne_zero K z hq hq_root).trans
      degree_le_natDegree)).trans hq_deg
  have hz_rank : Module.finrank K L = (minpoly K z).natDegree := by
    have h := IntermediateField.adjoin.finrank (IsIntegral.of_finite K z)
    rw [adjoin_eq_top_of_adjoin_eq_top ℚ hgen, IntermediateField.finrank_top'] at h
    exact h
  have hK : K ≠ ⊤ := by
    intro h
    have ha : Algebra.adjoin ℚ ({t} : Set L) = ⊤ :=
      IntermediateField.adjoin_eq_top_iff.mp h
    have he : σ = AlgHom.id ℚ L := by
      apply AlgHom.ext_of_adjoin_eq_top ha
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      change σ (z + z⁻¹) = z + z⁻¹
      rw [map_add, map_inv₀, hσ, inv_inv, add_comm]
    exact hne (hσ.symm.trans (congrArg (fun f : L →ₐ[ℚ] L ↦ f z) he))
  have hz_rank_two : Module.finrank K L = 2 := by
    have hpos : 0 < Module.finrank K L := Module.finrank_pos
    have hupper : Module.finrank K L ≤ 2 := hz_rank ▸ hz_deg
    have hnotone : Module.finrank K L ≠ 1 :=
      fun h ↦ hK (IntermediateField.finrank_eq_one_iff_eq_top.mp h)
    omega
  calc
    Module.finrank ℚ L = Module.finrank ℚ K * Module.finrank K L :=
      (Module.finrank_mul_finrank ℚ K L).symm
    _ = Module.finrank ℚ K * 2 := by rw [hz_rank_two]
    _ = 2 * (minpoly ℚ t).natDegree := by
      rw [mul_comm, show Module.finrank ℚ K = (minpoly ℚ t).natDegree from
        IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ t)]

private theorem primitive_trace_degree {n : ℕ} (hn : 2 < n) {L : Type*}
    [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] [IsCyclotomicExtension {n} ℚ L]
    {z : L} (hz : IsPrimitiveRoot z n) :
    n.totient = 2 * (minpoly ℚ (z + z⁻¹)).natDegree := by
  have hn_pos : 0 < n := by omega
  have hn0 : NeZero n := ⟨hn_pos.ne'⟩
  have hz0 : z ≠ 0 := hz.ne_zero hn_pos.ne'
  have hgen : ℚ⟮z⟯ = ⊤ := by
    rw [IntermediateField.adjoin_eq_top_iff]
    exact IsCyclotomicExtension.adjoin_primitive_root_eq_top hz
  have hirr := cyclotomic.irreducible_rat hn_pos
  let e := hz.embeddingsEquivPrimitiveRoots L hirr
  let zi : ↥(primitiveRoots n L) := ⟨z⁻¹, (mem_primitiveRoots hn_pos).mpr hz.inv⟩
  let σ := e.symm zi
  have hσ : σ z = z⁻¹ :=
    (hz.embeddingsEquivPrimitiveRoots_apply_coe L hirr σ).symm.trans
      (congrArg Subtype.val (e.apply_symm_apply zi))
  have hne : z⁻¹ ≠ z := by
    intro he
    have hsq : z ^ 2 = 1 := by
      calc
        z ^ 2 = z * z := pow_two z
        _ = z * z⁻¹ := congrArg (z * ·) he.symm
        _ = 1 := mul_inv_cancel₀ hz0
    exact hz.pow_ne_one_of_pos_of_lt (by decide) hn hsq
  exact (IsCyclotomicExtension.finrank L hirr).symm.trans (trace_degree hz0 hgen σ hσ hne)

private theorem primitive_six_trace {L : Type*} [Field L] {w : L}
    (h : IsPrimitiveRoot w 6) : w + w⁻¹ = 1 := by
  have h0 := h.ne_zero (by decide : (6 : ℕ) ≠ 0)
  have hroot := h.isRoot_cyclotomic (by decide : 0 < (6 : ℕ))
  rw [cyclotomic_six, IsRoot.def] at hroot
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_one] at hroot
  apply (mul_right_cancel₀ h0)
  rw [add_mul, inv_mul_cancel₀ h0, one_mul]
  linear_combination hroot

private theorem primitive_four_trace {L : Type*} [Field L] {w : L}
    (h : IsPrimitiveRoot w 4) : w + w⁻¹ = 0 := by
  have h0 := h.ne_zero (by decide : (4 : ℕ) ≠ 0)
  have hsq : w ^ 2 = -1 := (IsPrimitiveRoot.pow (by decide : 0 < (4 : ℕ)) h
    (by decide : 4 = 2 * 2)).eq_neg_one_of_two_right
  apply (mul_right_cancel₀ h0)
  rw [add_mul, inv_mul_cancel₀ h0, zero_mul, ← pow_two, hsq, neg_add_cancel]

private theorem shift_factor (m k : ℕ) (hm : 0 < m) (hk : 2 < k) (c : ℚ)
    (htrace : ∀ {L : Type} [Field L] [Algebra ℚ L] {w : L},
      IsPrimitiveRoot w k → w + w⁻¹ = algebraMap ℚ L c) :
    ∃ f : ℚ[X], Irreducible f ∧ f ∣ dickson 1 (1 : ℚ) m - C c ∧
      (k * m).totient = 2 * f.natDegree := by
  have hk_pos : 0 < k := by omega
  have hn : 0 < k * m := Nat.mul_pos hk_pos hm
  have hn_nat : NeZero (k * m) := ⟨hn.ne'⟩
  have hn_cast : NeZero ((k * m : ℕ) : ℚ) := ⟨by exact_mod_cast hn.ne'⟩
  let L := CyclotomicField (k * m) ℚ
  have hcyclo : IsCyclotomicExtension {k * m} ℚ L :=
    CyclotomicField.isCyclotomicExtension _ _
  let z : L := IsCyclotomicExtension.zeta (k * m) ℚ L
  have hz : IsPrimitiveRoot z (k * m) := IsCyclotomicExtension.zeta_spec (k * m) ℚ L
  have hz0 : z ≠ 0 := hz.ne_zero hn.ne'
  have hw : IsPrimitiveRoot (z ^ m) k := IsPrimitiveRoot.pow hn hz (Nat.mul_comm k m)
  let t := z + z⁻¹
  have ht : aeval t (dickson 1 (1 : ℚ) m - C c) = 0 := by
    simp only [map_sub, aeval_C, sub_eq_zero]
    rw [aeval_def, eval₂_eq_eval_map, map_dickson, map_one]
    exact (dickson_one_one_eval_add_inv z z⁻¹ (mul_inv_cancel₀ hz0) m).trans
      (by rw [inv_pow]; exact htrace hw)
  have hn_gt : 2 < k * m :=
    hk.trans_le (Nat.le_mul_of_pos_right _ hm)
  exact ⟨minpoly ℚ t, minpoly.irreducible (IsIntegral.of_finite ℚ t),
    minpoly.dvd ℚ t ht, primitive_trace_degree hn_gt hz⟩

/-- The third shift of `D_m+2` has an irreducible divisor of degree exactly
half the totient of `6m`. -/
theorem shift_three_factor (m : ℕ) (hm : 0 < m) :
    ∃ f : ℚ[X], Irreducible f ∧ f ∣ dickson 1 (1 : ℚ) m - 1 ∧
      (6 * m).totient = 2 * f.natDegree := by
  simpa only [C_1] using shift_factor m 6 hm (by decide) 1
    (fun h ↦ (primitive_six_trace h).trans (map_one _).symm)

theorem shift_three_balanced_obstruction (m : ℕ) (hm : 0 < m) {p q : ℚ[X]}
    (hp : p ≠ 0) (hq : q ≠ 0) (h : dickson 1 (1 : ℚ) m - 1 = p * q)
    (hp_deg : 2 * p.natDegree ≤ m) (hq_deg : 2 * q.natDegree ≤ m) :
    (6 * m).totient ≤ m := by
  obtain ⟨f, hirr, hdvd, hdeg⟩ := shift_three_factor m hm
  rw [h] at hdvd
  rcases hirr.prime.dvd_mul.mp hdvd with hfp | hfq
  · rw [hdeg]
    exact (Nat.mul_le_mul_left _ (natDegree_le_of_dvd hfp hp)).trans hp_deg
  · rw [hdeg]
    exact (Nat.mul_le_mul_left _ (natDegree_le_of_dvd hfq hq)).trans hq_deg

private theorem dickson_natDegree (m : ℕ) : (dickson 1 (1 : ℚ) m).natDegree = m := by
  induction m using Nat.twoStepInduction with
  | zero => norm_num [dickson_zero]
  | one => simp
  | more n ih₀ ih₁ =>
    have hnext : dickson 1 (1 : ℚ) (n + 1) ≠ 0 := fun h ↦ by simp [h] at ih₁
    have hmul : (X * dickson 1 (1 : ℚ) (n + 1)).natDegree = n + 2 := by
      rw [natDegree_mul X_ne_zero hnext, natDegree_X, ih₁]
      omega
    rw [dickson_add_two, C_1, one_mul, natDegree_sub_eq_left_of_natDegree_lt, hmul]
    rw [ih₀, hmul]
    omega

theorem shift_three_irreducible_of_full_totient {m : ℕ} (hm : 0 < m)
    (htot : (6 * m).totient = 2 * m) :
    Irreducible (dickson 1 (1 : ℚ) m - 1) := by
  let D := dickson 1 (1 : ℚ) m - 1
  have hdeg : D.natDegree = m := by
    change (dickson 1 (1 : ℚ) m - 1).natDegree = m
    rw [natDegree_sub_eq_left_of_natDegree_lt, dickson_natDegree]
    simpa [dickson_natDegree] using hm
  have hD : D ≠ 0 := fun h ↦ hm.ne' (hdeg.symm.trans (by simp [h]))
  obtain ⟨f, hirr, hdvd, hfd⟩ := shift_three_factor m hm
  rw [htot] at hfd
  have hle : D.natDegree ≤ f.natDegree := by omega
  exact (associated_of_dvd_of_natDegree_le hdvd hD hle).irreducible hirr

theorem sextic_irreducible : Irreducible (dickson 1 (1 : ℚ) 6 - 1) :=
  shift_three_irreducible_of_full_totient (by decide) (by decide)

private theorem dickson_two_pow_irreducible (a : ℕ) :
    Irreducible (dickson 1 (1 : ℚ) (2 ^ a)) := by
  have hpos : 0 < (2 : ℕ) ^ a := by positivity
  obtain ⟨f, hirr, hdvd, hdeg⟩ := shift_factor (2 ^ a) 4 hpos (by decide) 0
    (fun h ↦ (primitive_four_trace h).trans (map_zero _).symm)
  rw [C_0, sub_zero] at hdvd
  have htot : (4 * 2 ^ a : ℕ).totient = 2 * 2 ^ a := by
    calc
      (4 * 2 ^ a : ℕ).totient = ((2 : ℕ) ^ ((a + 1) + 1)).totient := by
        have he : (2 : ℕ) ^ ((a + 1) + 1) = 2 ^ a * 4 := by
          rw [show a + 1 + 1 = a + 2 by omega, pow_add]
          norm_num
        rw [he, mul_comm 4]
      _ = 2 * 2 ^ a := by
        rw [Nat.totient_prime_pow_succ Nat.prime_two, pow_succ]
        simp [mul_comm]
  rw [htot] at hdeg
  have hD : dickson 1 (1 : ℚ) (2 ^ a) ≠ 0 := by
    intro h
    have hd := dickson_natDegree (2 ^ a)
    rw [h, natDegree_zero] at hd
    omega
  exact (associated_of_dvd_of_natDegree_le hdvd hD
    (by rw [dickson_natDegree]; omega)).irreducible hirr

/-- The degree of each irreducible factor of `D_(2^a * b)` is a multiple of `2^a`. -/
theorem shift_two_irreducible_degree (a b : ℕ) {f : ℚ[X]} (hf : Irreducible f)
    (hdf : f ∣ dickson 1 (1 : ℚ) (2 ^ a * b)) : 2 ^ a ∣ f.natDegree := by
  have hf_fact : Fact (Irreducible f) := ⟨hf⟩
  let L := AdjoinRoot f
  let hfinite : FiniteDimensional ℚ L := (AdjoinRoot.powerBasis hf.ne_zero).finite
  let t : L := AdjoinRoot.root f
  let y := aeval t (dickson 1 (1 : ℚ) b)
  have hroot : aeval y (dickson 1 (1 : ℚ) (2 ^ a)) = 0 := by
    rw [← aeval_comp, ← dickson_one_one_mul]
    exact aeval_eq_zero_of_dvd_aeval_eq_zero hdf (AdjoinRoot.eval₂_root f)
  have hirr := dickson_two_pow_irreducible a
  have hsame : (dickson 1 (1 : ℚ) (2 ^ a)).natDegree = (minpoly ℚ y).natDegree := by
    let P := dickson 1 (1 : ℚ) (2 ^ a)
    calc
      P.natDegree = (C P.leadingCoeff * minpoly ℚ y).natDegree :=
        congrArg natDegree (minpoly.Irreducible.eq_minpoly hirr hroot)
      _ = (minpoly ℚ y).natDegree := by
        rw [mul_comm, natDegree_mul_C (leadingCoeff_ne_zero.mpr hirr.ne_zero)]
  have hdim : Module.finrank ℚ L = f.natDegree :=
    (AdjoinRoot.powerBasis hf.ne_zero).finrank
  rw [← dickson_natDegree (2 ^ a), hsame, ← hdim]
  exact minpoly.degree_dvd (IsIntegral.of_finite ℚ y)

/-- All nonzero divisors of `D_(2^a * b)` have degree a multiple of `2^a`. -/
theorem shift_two_divisor_degree (a b : ℕ) {p : ℚ[X]} (hp : p ≠ 0)
    (hd : p ∣ dickson 1 (1 : ℚ) (2 ^ a * b)) : 2 ^ a ∣ p.natDegree := by
  let factors := normalizedFactors p
  have ha : Associated factors.prod p := UniqueFactorizationMonoid.prod_normalizedFactors hp
  have hn : (0 : ℚ[X]) ∉ factors := zero_notMem_normalizedFactors p
  have hprod : factors.prod ≠ 0 := Multiset.prod_ne_zero hn
  have hnd : factors.prod.natDegree = p.natDegree :=
    Nat.le_antisymm (natDegree_le_of_dvd ha.dvd hp)
      (natDegree_le_of_dvd ha.symm.dvd hprod)
  rw [← hnd, natDegree_multiset_prod factors hn]
  apply Multiset.dvd_sum
  intro d h
  obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.mp h
  exact shift_two_irreducible_degree a b (irreducible_of_normalized_factor _ hf)
    ((dvd_of_mem_normalizedFactors hf).trans hd)

/-- The second shift of `D_m+2` never splits into two equal-degree rational factors. -/
theorem shift_two_no_equal_factors {m : ℕ} (hm : 0 < m) {p q : ℚ[X]}
    (h : dickson 1 (1 : ℚ) m = p * q) : p.natDegree ≠ q.natDegree := by
  intro heq
  have hdeg := dickson_natDegree m
  rw [h] at hdeg
  have h0 : p * q ≠ 0 := fun hzero ↦ hm.ne' (hdeg.symm.trans (by rw [hzero, natDegree_zero]))
  have hp0 : p ≠ 0 := fun hzero ↦ h0 (by rw [hzero, zero_mul])
  have hq0 : q ≠ 0 := fun hzero ↦ h0 (by rw [hzero, mul_zero])
  obtain ⟨a, b, hb, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  obtain ⟨c, hc⟩ := shift_two_divisor_degree a b hp0 ⟨q, h⟩
  have hcancel : (2 : ℕ) ^ a * b = 2 ^ a * (2 * c) := by
    rw [natDegree_mul hp0 hq0, ← heq, hc] at hdeg
    rw [← hdeg]
    ring
  have htwo : (2 : ℕ) ∣ b := ⟨c, Nat.eq_of_mul_eq_mul_left (by positivity) hcancel⟩
  exact (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr htwo)

#print axioms shift_three_factor
#print axioms shift_three_balanced_obstruction
#print axioms shift_three_irreducible_of_full_totient
#print axioms sextic_irreducible
#print axioms shift_two_irreducible_degree
#print axioms shift_two_divisor_degree
#print axioms shift_two_no_equal_factors

end Erdos396DicksonDegree
