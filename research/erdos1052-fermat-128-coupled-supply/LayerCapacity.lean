import CrossValuation
import PriorReduction

/-!
# Counts of repeated suppliers in the 65537 exponent-128 branch
-/

open scoped BigOperators

namespace Erdos1052Fermat128

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1 (erdos1052_fresh_layer_general)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.Erdos1052Factor (two_component_mod3_repeated)

private theorem fresh_congruent {q x : ℕ} (hq : q.Prime)
    (hd : q ∣ x ^ 65537 + 1) (hprev : ¬ q ∣ x + 1) : q % 65537 = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  let z : ZMod q := x
  have hneg : z ^ 65537 = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ q).mpr hd
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h
    dsimp [z]
    linear_combination h
  have hz_ne : z ≠ 0 := by
    intro zero
    rw [zero, zero_pow (by decide : (65537 : ℕ) ≠ 0)] at hneg
    exact one_ne_zero (neg_eq_zero.mp hneg.symm)
  have hcycle : orderOf z ∣ 2 * 65537 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hneg]
    ring
  have hord : 65537 ∣ orderOf z := by
    by_contra nd
    have coprime : (orderOf z).Coprime 65537 :=
      (prime_F.coprime_iff_not_dvd.mpr nd).symm
    have small : orderOf z ∣ 2 := coprime.dvd_of_dvd_mul_right hcycle
    have square := orderOf_dvd_iff_pow_eq_one.mp small
    have heq : z ^ 65537 = z := by
      change z ^ (2 * 32768 + 1) = z
      rw [pow_succ, pow_mul, square, one_pow, one_mul]
    have hZ : z + 1 = 0 := by rw [← heq, hneg]; ring
    exact hprev ((ZMod.natCast_eq_zero_iff _ q).mp (by
      simpa only [Nat.cast_add, Nat.cast_one, z] using hZ))
  have h := hord.trans (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz_ne))
  obtain ⟨j, hj⟩ := h
  have positive := hq.pos
  have whole : q = 1 + 65537 * j := by omega
  omega

/-- Repeated odd primes whose components cannot supply 65537, by their base
residue alone. The base 65537 itself is included. -/
def unavailable (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun q => q = 65537 ∨ q % 65537 = 1)

/-- Each fresh 65537-cyclotomic layer supplies a distinct repeated prime
congruent to 1 modulo 65537. This strengthens the cardinality-only count in
proxical's PR #51039 by retaining the residues of the witnesses. -/
theorem unavailable_layer_count {m : ℕ} {S : Finset ℕ} (hm : m % 32 = 16)
    (hforce : ∀ q : ℕ, q.Prime → q % 3 = 2 → q ∣ 2 ^ m + 1 → q ∈ S) :
    padicValNat 65537 m + 1 ≤ (unavailable S).card := by
  classical
  let k := padicValNat 65537 m
  obtain ⟨u, hu⟩ : 65537 ^ k ∣ m := pow_padicValNat_dvd
  have uEven : Even u := by
    have mEven : Even m := Nat.even_iff.mpr (by omega)
    rw [hu, Nat.even_mul] at mEven
    exact mEven.resolve_left (Nat.not_even_iff_odd.mpr ((by decide : Odd (65537 : ℕ)).pow (n := k)))
  let exponent (i : ℕ) := u * 65537 ^ i
  have hstep (i : ℕ) : exponent (i + 1) = exponent i * 65537 := by
    dsimp [exponent]
    rw [pow_succ, mul_assoc]
  have hlevel (i : ℕ) (hi : i ≤ k) : 2 ^ exponent i + 1 ∣ 2 ^ m + 1 := by
    have heq : m = exponent i * 65537 ^ (k - i) := by
      calc
        m = 65537 ^ k * u := hu
        _ = u * (65537 ^ i * 65537 ^ (k - i)) := by
          rw [← pow_add, Nat.add_sub_of_le hi, mul_comm]
        _ = exponent i * 65537 ^ (k - i) := by rw [mul_assoc]
    rw [heq, pow_mul (2 : ℕ) (exponent i) (65537 ^ (k - i))]
    simpa only [one_pow] using (by decide : Odd (65537 : ℕ)).pow (n := k - i)
      |>.nat_add_dvd_pow_add_pow (2 ^ exponent i) 1
  have subset_next (i : ℕ) : 2 ^ exponent i + 1 ∣ 2 ^ exponent (i + 1) + 1 := by
    rw [hstep, pow_mul (2 : ℕ) (exponent i) 65537]
    simpa only [one_pow] using (by decide : Odd (65537 : ℕ)).nat_add_dvd_pow_add_pow (2 ^ exponent i) 1
  let : Fact (Nat.Prime 65537) := ⟨prime_F⟩
  have seed : 65537 ∣ 2 ^ m + 1 :=
    Nat.dvd_of_factorization_pos (by rw [two_to_F_valuation hm]; omega)
  have base : (2 : ZMod 65537) ^ u + 1 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr seed
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
    rw [hu, mul_comm (65537 ^ k) u, pow_mul, ZMod.pow_card_pow] at h
    exact h
  have seed_level (i : ℕ) : 65537 ∣ 2 ^ exponent i + 1 := by
    apply modular_dvd
    dsimp [exponent]
    rw [pow_mul, ZMod.pow_card_pow]
    exact base
  have mod3 (i : ℕ) : 2 ^ exponent i % 3 = 1 := by
    obtain ⟨j, hj⟩ := (uEven.mul_right (65537 ^ i)).two_dvd
    change exponent i = 2 * j at hj
    rw [hj, pow_mul]
    change 4 ^ j ≡ 1 [MOD 3]
    simpa using (show 4 ≡ 1 [MOD 3] by decide).pow j
  let T (i : ℕ) := (unavailable S).filter (fun q => q ∣ 2 ^ exponent i + 1)
  have count (i : ℕ) (hi : i ≤ k) : i + 1 ≤ (T i).card := by
    induction i with
    | zero =>
      have hmem : 65537 ∈ unavailable S := Finset.mem_filter.mpr
        ⟨hforce 65537 prime_F (by decide) seed, Or.inl rfl⟩
      exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨hmem, seed_level 0⟩⟩
    | succ i ih =>
      obtain ⟨q, hq, _, h3, hqnext, hqprev⟩ :=
        erdos1052_fresh_layer_general prime_F (by decide) (by decide) (mod3 i) (seed_level i)
      have div_next : q ∣ 2 ^ exponent (i + 1) + 1 := by rwa [hstep, pow_mul]
      have mem_S := hforce q hq h3 (div_next.trans (hlevel (i + 1) hi))
      have residue := fresh_congruent hq hqnext hqprev
      have mem_U : q ∈ unavailable S := Finset.mem_filter.mpr ⟨mem_S, Or.inr residue⟩
      have mem_next : q ∈ T (i + 1) := Finset.mem_filter.mpr ⟨mem_U, div_next⟩
      have not_prev : q ∉ T i := fun h => hqprev (Finset.mem_filter.mp h).2
      have sub : insert q (T i) ⊆ T (i + 1) := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact mem_next
        · obtain ⟨hpU, hpdiv⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨hpU, hpdiv.trans (subset_next i)⟩
      have hcard := Finset.card_le_card sub
      rw [Finset.card_insert_of_notMem not_prev] at hcard
      exact (Nat.add_le_add_right (ih (Nat.le_of_succ_le hi)) 1).trans hcard
  exact (count k le_rfl).trans (Finset.card_le_card (Finset.filter_subset _ _))

theorem unavailable_zero {S : Finset ℕ} {q : ℕ} (hq : q ∈ unavailable S) (e : ℕ) :
    (1 + q ^ e).factorization 65537 = 0 := by
  let : Fact (Nat.Prime 65537) := ⟨prime_F⟩
  obtain ⟨_, eq | mod⟩ := Finset.mem_filter.mp hq
  · subst q
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    by_cases e0 : e = 0
    · subst e
      norm_num at hd
    · have hpow : 65537 ∣ (65537 : ℕ) ^ e := dvd_pow_self _ e0
      have one : 65537 ∣ 1 := (Nat.dvd_add_left hpow).mp hd
      exact prime_F.not_dvd_one one
  · apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have h := (ZMod.natCast_eq_zero_iff _ 65537).mpr hd
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow] at h
    have cast : (q : ZMod 65537) = 1 := by
      rw [← ZMod.natCast_mod, mod, Nat.cast_one]
    rw [cast, one_pow] at h
    exact (by decide : (1 + 1 : ZMod 65537) ≠ 0) h

theorem card_cap_121 {S : Finset ℕ} (seed : 65537 ∈ S)
    (size : ∀ z ∈ S, S.card + 3 ≤ z)
    (thin : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    S.card ≤ 121 := by
  let f (z : ℕ) := ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))
  have pos {z : ℕ} (hz : z ∈ S) : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by
    have h : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast size z hz
    linarith
  have cost (z : ℕ) (hz : z ∈ S) : 1 ≤ f z := by
    apply (le_div_iff₀ (pos hz)).mpr
    linarith [Nat.cast_nonneg (α := ℚ) S.card]
  have rest : 1 ≤ ∏ z ∈ S.erase 65537, f z :=
    Finset.one_le_prod fun z hz => cost z (Finset.mem_of_mem_erase hz)
  change (∏ z ∈ S, f z) ≤ _ at thin
  rw [← Finset.mul_prod_erase _ _ seed] at thin
  have first := (le_mul_of_one_le_right (show 0 ≤ f 65537 by linarith [cost 65537 seed]) rest).trans thin
  have h := (div_le_iff₀ (pos seed)).mp first
  by_contra! too_many
  have hn : (122 : ℚ) ≤ S.card := by exact_mod_cast too_many
  norm_num at h
  linarith

theorem repeated_supplier_count {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h5 : 5 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 25000 ≤ z) (hm : padicValNat 2 n % 32 = 16)
    (hcard : S.card ≤ 121) :
    (S.filter fun q => 65537 ∣ 1 + q ^ n.factorization q).card +
      padicValNat 65537 (padicValNat 2 n) ≤ 120 := by
  let T := S.filter (fun q => 65537 ∣ 1 + q ^ n.factorization q)
  have count := unavailable_layer_count hm (two_component_mod3_repeated hn h5 hS hge hm)
  have disjoint : Disjoint T (unavailable S) := by
    apply Finset.disjoint_left.mpr
    intro q hq hu
    have dvd : 65537 ∣ 1 + q ^ n.factorization q := (Finset.mem_filter.mp hq).2
    have positive := prime_F.factorization_pos_of_dvd (by omega : 1 + q ^ n.factorization q ≠ 0) dvd
    rw [unavailable_zero hu] at positive
    omega
  have t_sub : T ⊆ S := Finset.filter_subset _ _
  have u_sub : unavailable S ⊆ S := Finset.filter_subset _ _
  have both := Finset.card_le_card (Finset.union_subset t_sub u_sub)
  rw [Finset.card_union_of_disjoint disjoint] at both
  change T.card + padicValNat 65537 (padicValNat 2 n) ≤ 120
  omega

/-- At maximal 2-component supply, Q is the only possible repeated supplier
of 65537 beyond the unavailable cyclotomic layers. -/
theorem maximal_layers {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h5 : 5 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 25000 ≤ z)
    (hm : padicValNat 2 n % 32 = 16)
    (hmax : padicValNat 65537 (padicValNat 2 n) = 119)
    (hcard : S.card ≤ 121) (hQ : 14379237889 ∈ S) :
    ∑ q ∈ S, (1 + q ^ n.factorization q).factorization 65537 =
      (1 + 14379237889 ^ n.factorization 14379237889).factorization 65537 := by
  classical
  have at_least := unavailable_layer_count hm
    (two_component_mod3_repeated hn h5 hS hge hm)
  rw [hmax] at at_least
  have not_Q : 14379237889 ∉ unavailable S := by
    intro h
    have h' := (Finset.mem_filter.mp h).2
    norm_num at h'
  have sub : unavailable S ⊆ S.erase 14379237889 := by
    intro q hq
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_of_mem_filter q hq⟩
    rintro rfl
    exact not_Q hq
  have upper := Finset.card_erase_of_mem hQ
  have equal : unavailable S = S.erase 14379237889 :=
    Finset.eq_of_subset_of_card_le sub (by omega)
  rw [← Finset.sum_erase_add _ _ hQ, ← equal]
  rw [Finset.sum_eq_zero (fun q hq => unavailable_zero hq (n.factorization q)), zero_add]

set_option maxRecDepth 8000 in
theorem maximal_repeated_supplier_active {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h5 : 5 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 25000 ≤ z)
    (hm : padicValNat 2 n % 32 = 16)
    (hmax : padicValNat 65537 (padicValNat 2 n) = 119)
    (hcard : S.card ≤ 121) (hQ : 14379237889 ∈ S)
    (hE : n.factorization 65537 % 256 = 128)
    (hrepeated : n.factorization 65537 ≤
      1 + padicValNat 65537 (padicValNat 2 n) +
      2 * (∑ q ∈ S, (1 + q ^ n.factorization q).factorization 65537)) :
    n.factorization 14379237889 % 8192 = 4096 ∧
      4096 * 65537 ^ 3 ≤ n.factorization 14379237889 := by
  have sums := maximal_layers hn h5 hS hge hm hmax hcard hQ
  have hE' : 128 ≤ n.factorization 65537 := by omega
  let D := n.factorization 14379237889
  have least : 4 ≤ (14379237889 ^ D + 1).factorization 65537 := by
    rw [hmax, sums, Nat.add_comm 1 (14379237889 ^ n.factorization 14379237889)] at hrepeated
    dsimp only [D]
    omega
  rw [Q_to_F_valuation] at least
  by_cases active : D % 8192 = 4096
  · refine ⟨active, ?_⟩
    rw [if_pos active] at least
    have three : 3 ≤ padicValNat 65537 D := by omega
    have hF : 65537 ^ 3 ∣ D := (pow_dvd_pow 65537 three).trans pow_padicValNat_dvd
    have h4096 : 4096 ∣ D := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have reduce := Nat.mod_mod_of_dvd D (by decide : 4096 ∣ 8192)
      rw [active, Nat.mod_self] at reduce
      exact reduce.symm
    have coprime : Nat.Coprime 4096 (65537 ^ 3) :=
      ((by decide : Nat.Coprime 2 65537).pow_left 12).pow_right 3
    have both := coprime.mul_dvd_of_dvd_of_dvd h4096 hF
    have pos := Nat.mod_le D 8192
    rw [active] at pos
    exact Nat.le_of_dvd ((by decide : 0 < (4096 : ℕ)).trans_le pos) both
  · rw [if_neg active] at least
    omega

#print axioms fresh_congruent
#print axioms unavailable_layer_count
#print axioms unavailable_zero
#print axioms card_cap_121
#print axioms repeated_supplier_count
#print axioms maximal_layers
#print axioms maximal_repeated_supplier_active

end Erdos1052Fermat128
