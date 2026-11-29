import RepeatedBounds
import UnitaryBalance

/-! Apply the modular and finite bounds to the unique component supplying 7927. -/

namespace Erdos1052Source7927

open Finset
open Erdos1052Fermat128 (componentValuation)
open private balance from UnitaryBalance

def core : Finset ℕ := {3, 5, 7, 19, 31, 223, 991, 1783, 7927}

def component (n q : ℕ) : ℕ := 1 + q ^ n.factorization q

private theorem corePrime {q : ℕ} (hq : q ∈ core) :
    q.Prime ∧ q ≠ 2 ∧ (q < 1899 ∨ q = 7927) := by
  simp only [core, mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem coreSupplier {r : ℕ} (hr : r ∈ core) (hrlt : r < 1899) :
    r = 19 ∨ r = 1783 ∨ ∃ q ∈ core, r ∣ q + 1 := by
  simp only [core, mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr ⟨5, by decide, by decide⟩)
  · exact Or.inr (Or.inr ⟨19, by decide, by decide⟩)
  · exact Or.inr (Or.inr ⟨223, by decide, by decide⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨991, by decide, by decide⟩)
  · exact Or.inr (Or.inr ⟨1783, by decide, by decide⟩)
  · exact Or.inr (Or.inr ⟨7927, by decide, by decide⟩)
  · exact Or.inr (Or.inl rfl)
  · omega

private theorem supplied_positive {n r q : ℕ} (hr : r.Prime)
    (hd : r ∣ component n q) : 0 < componentValuation n r q :=
  hr.factorization_pos_of_dvd (by positivity) hd

private theorem component_le {n r q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hq : q ∈ n.primeFactors) :
    componentValuation n r q ≤ n.factorization r := by
  rw [balance hn hr hr2]
  exact single_le_sum (fun _ _ => Nat.zero_le _) hq

private theorem saturated {n r x y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hOne : n.factorization r = 1)
    (hx : x ∈ n.primeFactors) (hy : y ∈ n.primeFactors) (hne : x ≠ y)
    (hd : r ∣ component n y) :
    ¬ r ∣ component n x := by
  intro hd'
  have hsub : ({x, y} : Finset ℕ) ⊆ n.primeFactors := insert_subset hx (singleton_subset_iff.mpr hy)
  have hs := sum_le_sum_of_subset (f := componentValuation n r) hsub
  rw [sum_pair hne, ← balance hn hr hr2, hOne] at hs
  have h1 := supplied_positive hr hd
  have h2 := supplied_positive hr hd'
  omega

/-- Admissibility at cardinality at least eight puts every repeated prime above 5776. -/
theorem eight_member_floor {S : Finset ℕ} (hc : 8 ≤ S.card)
    (hdom : ∀ p ∈ S, S.card + 3 ≤ p)
    (hcap : (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097) :
    ∀ p ∈ S, 5777 ≤ p := by
  let f (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 2 - S.card)
  have hden (q) (hq : q ∈ S) : 0 < (q : ℚ) - 2 - S.card := by
    have h : (S.card : ℚ) + 3 ≤ q := by exact_mod_cast hdom q hq
    linarith only [h]
  have hone (q) (hq : q ∈ S) : 1 ≤ f q := by
    apply (le_div_iff₀ (hden q hq)).mpr
    have hc0 : (0 : ℚ) ≤ S.card := by positivity
    linarith only [hc0]
  intro p hp
  have hle : f p ≤ (∏ q ∈ S, f q) := by
    rw [← mul_prod_erase S f hp]
    exact le_mul_of_one_le_right (zero_le_one.trans (hone p hp))
      (one_le_prod fun q hq => hone q (mem_of_mem_erase hq))
  have hp' : (p : ℚ) + 1 ≤ 2101 / 2097 * ((p : ℚ)-2-S.card) :=
    (div_le_iff₀ (hden p hp)).mp (hle.trans hcap)
  have hr : (8 : ℚ) ≤ S.card := by exact_mod_cast hc
  have hlin : 23107 ≤ 4 * (p : ℚ) := by linarith only [hp', hr]
  have hnat : 23107 ≤ 4 * p := by exact_mod_cast hlin
  omega

private theorem core_simple {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hfloor : ∀ p ∈ S, 5777 ≤ p) (hcore : ∀ p ∈ core, p ∣ n)
    (hsquare : ¬ 7927^2 ∣ n) {q : ℕ} (hq : q ∈ core) : n.factorization q = 1 := by
  obtain ⟨hprime, hq2, hcases⟩ := corePrime hq
  have hf := hprime.factorization_pos_of_dvd hn.2.ne' (hcore q hq)
  by_contra hnot
  have hqSq := (hprime.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 2 ≤ n.factorization q by omega)
  rcases hcases with hlt | rfl
  · have h := hfloor q ((hS q).mpr ⟨hprime, hq2, hqSq⟩)
    omega
  · exact hsquare hqSq

set_option maxHeartbeats 800000 in
/-- Necessary source alternatives under the branch premises for the simple prime 7927. -/
theorem branch_source {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hfloor : ∀ p ∈ S, 5777 ≤ p) (hcore : ∀ p ∈ core, p ∣ n)
    (hsquare : ¬ 7927^2 ∣ n)
    (hsmall : ∀ r, r.Prime → r ∣ n → r < 1899 → r = 2 ∨ r ∈ core) :
    ∃ q ∈ n.primeFactors, 7927 ∣ component n q ∧
      (∀ p ∈ n.primeFactors, 7927 ∣ component n p → p = q) ∧
      q ≠ 2 ∧ Odd (n.factorization q) ∧ q % 6 = 1 ∧
      (q ∈ S → 7738787715412653271 ≤ q ^ n.factorization q) ∧
      (q ∉ S → 19278463 ≤ q ∧ (q < 30106745 → q = 19278463)) := by
  have hOne {p} (hp : p ∈ core) := core_simple hn hS hfloor hcore hsquare hp
  have hpf {p} (hp : p ∈ core) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨(corePrime hp).1, hcore p hp, hn.2.ne'⟩
  have h7927 : Nat.Prime 7927 := (corePrime (by decide : 7927 ∈ core)).1
  have h7927ne : (7927 : ℕ) ≠ 2 := by decide
  have h7927one : n.factorization 7927 = 1 := hOne (by decide)
  have hsum : (∑ p ∈ n.primeFactors, componentValuation n 7927 p) = 1 :=
    (balance hn h7927 h7927ne).symm.trans h7927one
  obtain ⟨q,hq,hv⟩ : ∃ q ∈ n.primeFactors, 0 < componentValuation n 7927 q := by
    by_contra! hnot
    have hz := sum_eq_zero (s := n.primeFactors) (f := componentValuation n 7927)
      (fun p hp => Nat.eq_zero_of_le_zero (hnot p hp))
    omega
  have hd : 7927 ∣ component n q := Nat.dvd_of_factorization_pos hv.ne'
  have huni (p) (hp : p ∈ n.primeFactors) (hd' : 7927 ∣ component n p) : p = q := by
    by_contra hne
    exact saturated hn h7927 h7927ne h7927one hp hq hne hd hd'
  have hq2 : q ≠ 2 := by
    intro he
    subst q
    exact seed_excluded _ (by simpa only [component, Nat.add_comm 1] using hd)
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqfc : 7927 ∣ q ^ n.factorization q + 1 := by simpa only [component, Nat.add_comm 1] using hd
  have hqEx := exponent_odd hqfc
  have hqCore : q ∉ core := by
    intro hp
    have hshift : 7927 ∣ q+1 := by simpa only [hOne hp, pow_one] using hqfc
    rcases (corePrime hp).2.2 with h | rfl
    · have hle := Nat.le_of_dvd (Nat.succ_pos q) hshift
      omega
    · exact (by decide : ¬ 7927 ∣ 7927+1) hshift
  have hpermitted : Permitted (q ^ n.factorization q + 1) := by
    intro p hp hdv hlt
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    have hdp : p ∣ component n q := by simpa only [component, Nat.add_comm 1] using hdv
    have hpF : 0 < n.factorization p :=
      (supplied_positive hp hdp).trans_le (component_le hn hp hp2 hq)
    have hpCore := (hsmall p hp (Nat.dvd_of_factorization_pos hpF.ne') hlt).resolve_left hp2
    rcases coreSupplier hpCore hlt with h | h | ⟨r, hr, hrd⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · have hr' : p ∣ component n r := by
        simpa only [component, hOne hr, pow_one, Nat.add_comm 1] using hrd
      exact False.elim (saturated hn hp hp2 (hOne hpCore) hq (hpf hr)
        (fun h => hqCore (h.symm ▸ hr)) hr' hdp)
  have hq3 : q % 3 = 1 := by
    have h3 : Nat.Prime 3 := by norm_num
    have h0 : q % 3 ≠ 0 := by
      intro h
      have he := (Nat.prime_dvd_prime_iff_eq h3 hqp).mp (Nat.dvd_iff_mod_eq_zero.mpr h)
      exact hqCore (he ▸ (by decide : 3 ∈ core))
    have h2 : q % 3 ≠ 2 := by
      intro h
      have hd3 : 3 ∣ q+1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have hh := hpermitted 3 h3 (hd3.trans (odd_shift_dvd hqEx)) (by decide)
      exact (by decide : ¬ ((3 : ℕ) = 2 ∨ 3 = 19 ∨ 3 = 1783)) hh
    omega
  have hq6 : q % 6 = 1 := by
    have hqOdd := Nat.odd_iff.mp (hqp.odd_of_ne_two hq2)
    omega
  have h19sq : ¬ 19^2 ∣ q ^ n.factorization q + 1 := by
    intro hd19
    have h19 : Nat.Prime 19 := by norm_num
    have hnonzero : q ^ n.factorization q + 1 ≠ 0 := Nat.succ_ne_zero _
    have hval := (h19.pow_dvd_iff_le_factorization hnonzero).mp hd19
    have hle := component_le hn h19 (by decide) hq
    change (1 + q ^ n.factorization q).factorization 19 ≤ n.factorization 19 at hle
    rw [Nat.add_comm 1, hOne (by decide : 19 ∈ core)] at hle
    omega
  refine ⟨q, hq, hd, huni, hq2, hqEx, hq6, ?_, ?_⟩
  · intro hqS
    have he := (hqp.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS q).mp hqS).2.2
    exact repeated_floor hqp hq6 (hfloor q hqS) he hqfc hpermitted h19sq
  · intro hnot
    have hp := hqp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hq)
    have he : n.factorization q = 1 := by
      by_contra hne
      exact hnot ((hS q).mpr ⟨hqp, hq2,
        (hqp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
    rw [he, pow_one] at hqfc hpermitted h19sq
    exact shift_floor hqp hq6 hqfc hpermitted h19sq

#print axioms eight_member_floor
#print axioms branch_source

end Erdos1052Source7927
