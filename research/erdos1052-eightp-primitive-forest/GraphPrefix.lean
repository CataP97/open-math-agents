import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2
import PrefixCertificate

/-! A four-way split of the least residual prime in the nine-prime normalization. -/

namespace Erdos1052EightPrime

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

def Normalized (a C : ℕ) (R : Finset ℕ) : Prop :=
  (∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) ∧
  Disjoint R ({3, 7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ) ∧
  5 ∈ R ∧ C * 257 = 2 ^ a + 1 ∧
  C * 2 ^ 18 * (∏ q ∈ R, (q + 1)) = 2 ^ (a + 1) * 3 ^ 6 * (∏ q ∈ R, q) ∧
  (∑ q ∈ R, (q + 1).factorization 3) ≤ 6

def amount (R : Finset ℕ) : ℚ := ∏ q ∈ R, ((q : ℚ) + 1) / (q : ℚ)

theorem normalized_lower {a C : ℕ} {R : Finset ℕ} (h : Normalized a C R) (ha : 262 ≤ a) :
    threshold ≤ amount R := by
  obtain ⟨hpr, _, _, hsource, heq, _⟩ := h
  let X : ℚ := (2 : ℚ) ^ a
  let D : ℚ := ∏ q ∈ R, (q : ℚ)
  let U : ℚ := ∏ q ∈ R, ((q : ℚ) + 1)
  have hpD : 0 < D := prod_pos fun q hq => by exact_mod_cast (hpr q hq).1.pos
  have hpX : 0 < X := by dsimp [X]; positivity
  have hs : (C : ℚ) * 257 = X + 1 := by dsimp only [X]; exact_mod_cast hsource
  have he : (C : ℚ) * (262144 : ℚ) * U = X * 1458 * D := by
    have hv := congrArg (fun t : ℕ => (t : ℚ)) heq
    push_cast at hv
    rw [pow_succ] at hv
    dsimp only [X, D, U]
    nlinarith only [hv]
  have he' : (X + 1) * 131072 * U = X * 187353 * D := by
    have hmul := congrArg (fun x : ℚ => x * U) hs
    nlinarith only [hmul, he]
  have hA : amount R = ((187353 / 131072 : ℚ) * X) / (X + 1) := by
    unfold amount
    rw [prod_div_distrib]
    change U / D = _
    apply (div_eq_div_iff hpD.ne' (by positivity : X + 1 ≠ 0)).mpr
    nlinarith only [he']
  rw [hA]
  have hX : (2 : ℚ)^70 ≤ X := pow_le_pow_right₀ (by norm_num) (by omega)
  apply (le_div_iff₀ (by positivity : 0 < X + 1)).mpr
  norm_num [threshold] at hX ⊢
  linarith

private theorem factor_nonneg {q : ℕ} (hq : 32 ≤ q) : 0 ≤ factorBound q := by
  have hq' : (32 : ℚ) ≤ q := by exact_mod_cast hq
  unfold factorBound
  exact div_nonneg (by linarith) (by linarith)

private theorem price_pure_set (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 32 ≤ q ∧ 3 ∣ q + 1 ∧
      ∀ r ∈ (q + 1).primeFactors, r = 2 ∨ r = 3)
    (hcost : (∑ q ∈ P, (q + 1).factorization 3) ≤ 5) :
    (∏ q ∈ P, factorBound q) ≤ (24/23 : ℚ)*(71/70)^4 := by
  let t : ℚ := 71/70
  let b : ℚ := (24/23)/t
  have hb : 1 ≤ b := by norm_num [b, t]
  have ht : 1 ≤ t := by norm_num [t]
  have hp (q : ℕ) (hq : q ∈ P) : factorBound q ≤ t^(q+1).factorization 3 *
      (if q=47 then b else 1) := by
    obtain ⟨pr, sz, tr, sp⟩ := hP q hq
    by_cases h : q = 47
    · subst q
      decide +kernel
    · simpa [h, t] using pure_terminal_price pr sz h tr sp
  have hprod := prod_le_prod (fun q hq => factor_nonneg (hP q hq).2.1) hp
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_ite_eq'] at hprod
  calc
    _ ≤ t^(∑ q ∈ P, (q + 1).factorization 3) * (if 47 ∈ P then b else 1) := hprod
    _ ≤ t^5 * b := by
      apply mul_le_mul (pow_le_pow_right₀ ht hcost) _ _ (by positivity)
      · split <;> first | exact le_rfl | exact hb
      · split <;> positivity
    _ = _ := by norm_num [b, t]

private theorem amount_if_no_small {a C : ℕ} {R : Finset ℕ} (h : Normalized a C R)
    (hsize : ∀ q ∈ R.erase 5, 32 ≤ q) :
    amount R ≤ (6/5 : ℚ)*(128/125)*(30/29)*(24/23)*(71/70)^4 := by
  classical
  have hpkt := h
  obtain ⟨hvalid, _, h5, _, _, hcost⟩ := hpkt
  obtain ⟨_, hclosed, hunique, _, _, _, _⟩ := E11EightMod48.ElevenEight.forest_rules h
  obtain ⟨H, M, hH, hM, hHs, hMs, hU, _, hB⟩ :=
    E11EightMod48.E5RemainderLeaves.multi_remainder (K := ({5} : Finset ℕ))
      (singleton_subset_iff.mpr h5) hvalid hclosed hunique
  have into {T : Finset ℕ} (hT : T ⊆ R \ {5}) : T ⊆ R.erase 5 := by
    intro q hq
    obtain ⟨hin, hout⟩ := mem_sdiff.mp (hT hq)
    exact mem_erase.mpr ⟨by simpa using hout, hin⟩
  have hiH := into hH
  have hiM := into hM
  have hH32 (q : ℕ) (hq : q ∈ H) : 32 ≤ q := hsize q (hiH hq)
  have hM32 (q : ℕ) (hq : q ∈ M) : 32 < q := by
    have hn := hsize q (hiM hq)
    have hp := (hvalid q (mem_erase.mp (hiM hq)).2).1
    by_contra! hz
    have eq : q = 32 := by omega
    subst q
    norm_num at hp
  have hMbound := E11EightMod48.ForestMersenneTail.leaf_bound (b:=5) (by decide) (by decide) M
    (fun q hq => ⟨(hvalid q (mem_erase.mp (hiM hq)).2).1, hM32 q hq, hMs q hq⟩)
  have hMprice : (∏ q ∈ M, factorBound q) ≤ 128/125 := by
    convert hMbound using 1 <;> norm_num [factorBound]
  let P := H.filter (fun q => 5 ∣ q + 1)
  let Z := H.filter (fun q => ¬ 5 ∣ q + 1)
  have hPcard : P.card ≤ 1 := by
    apply card_le_one.mpr
    intro q hq r hr
    obtain ⟨hqH, hqd⟩ := mem_filter.mp hq
    obtain ⟨hrH, hrd⟩ := mem_filter.mp hr
    exact hU q hqH r hrH 5 (by simp) hqd hrd
  have hPprice : (∏ q ∈ P, factorBound q) ≤ 30/29 := by
    calc
      _ ≤ ∏ _q ∈ P, (30/29 : ℚ) := prod_le_prod
        (fun q hq => factor_nonneg (hH32 q (mem_filter.mp hq).1))
        (fun q hq => attached_to_five
          (hvalid q (mem_erase.mp (hiH (mem_filter.mp hq).1)).2).1 (hH32 q (mem_filter.mp hq).1)
          (mem_filter.mp hq).2)
      _ = (30/29 : ℚ)^P.card := prod_const _
      _ ≤ (30/29 : ℚ)^1 := pow_le_pow_right₀ (by norm_num) hPcard
      _ = 30/29 := pow_one _
  have hErase : (∑ q ∈ R.erase 5, (q + 1).factorization 3) ≤ 5 := by
    rw [← sum_erase_add _ _ h5, show (5 + 1 : ℕ).factorization 3 = 1 by decide +kernel] at hcost
    omega
  have hZSub : Z ⊆ R.erase 5 := (filter_subset _ _).trans hiH
  have hZcost := (sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => (q + 1).factorization 3)
    hZSub (fun _ _ _ => Nat.zero_le _)).trans hErase
  have hZprice := price_pure_set Z (fun q hq => by
    obtain ⟨hqH, hn5⟩ := mem_filter.mp hq
    obtain ⟨⟨d, hd, hdiv⟩, hs⟩ := hHs q hqH
    have h3 : 3 ∣ q+1 := by
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact hdiv
      · exact (hn5 hdiv).elim
    refine ⟨(hvalid q (mem_erase.mp (hZSub hq)).2).1, hH32 q hqH, h3, fun r hr => ?_⟩
    by_cases h2 : r=2
    · exact Or.inl h2
    · have rd := Nat.dvd_of_mem_primeFactors hr
      have hd' := hs r (Nat.prime_of_mem_primeFactors hr) h2 rd
      simp only [mem_insert, mem_singleton] at hd'
      rcases hd' with rfl | rfl
      · exact Or.inr rfl
      · exact (hn5 rd).elim) hZcost
  have hBand : amount R ≤ (6/5 : ℚ)*((∏ q ∈ H, factorBound q)*(∏ q ∈ M, factorBound q)) := by
    simpa [amount, factorBound, show (5 : ℚ) + 1 = 6 by norm_num] using hB
  have hHsplit : (∏ q ∈ H, factorBound q) =
      (∏ q ∈ P, factorBound q)*(∏ q ∈ Z, factorBound q) :=
    (prod_filter_mul_prod_filter_not H (fun q => 5 ∣ q+1) factorBound).symm
  have hMnon : 0 ≤ ∏ q ∈ M, factorBound q :=
    prod_nonneg fun q hq => factor_nonneg (hM32 q hq).le
  have hZnon : 0 ≤ ∏ q ∈ Z, factorBound q :=
    prod_nonneg fun q hq => factor_nonneg (hH32 q (mem_filter.mp hq).1)
  rw [hHsplit] at hBand
  calc
    _ ≤ _ := hBand
    _ ≤ (6/5 : ℚ)*(((30/29)*((24/23)*(71/70)^4))*(128/125)) := by gcongr
    _ = _ := by ring

theorem least_residual_prime {a C : ℕ} {R : Finset ℕ} (h : Normalized a C R) (ha : 262 ≤ a) :
    ∃ q ∈ R.erase 5, (∀ r ∈ R.erase 5, q ≤ r) ∧ q ∈ secondPrimeChoices := by
  classical
  have hpkt := h
  obtain ⟨hv, hban, h5, _, _, _⟩ := hpkt
  have hlo := normalized_lower h ha
  have hsmall : ∃ q ∈ R.erase 5, q ≤ 31 := by
    by_contra! hn
    have h := amount_if_no_small h (fun q hq => by have := hn q hq; omega)
    exact (not_lt_of_ge (hlo.trans h)) all_terminals_above_31_too_small
  obtain ⟨q0, hq0, h31⟩ := hsmall
  let T := R.erase 5
  have hT : T.Nonempty := ⟨q0, hq0⟩
  let q := T.min' hT
  have hq := T.min'_mem hT
  have hmin (r : ℕ) (hr : r ∈ T) : q ≤ r := T.min'_le r hr
  have hq31 := (hmin q0 hq0).trans h31
  obtain ⟨ne5, hqR⟩ := mem_erase.mp hq
  obtain ⟨pr, ne2, ne3⟩ := hv q hqR
  have hq5 : 5 < q := by
    by_contra! hl
    have tab : ∀ i : Fin 6, i.val.Prime → i.val=2 ∨ i.val=3 ∨ i.val=5 := by decide +kernel
    exact (tab ⟨q, by omega⟩ pr).elim ne2 (fun h => h.elim ne3 ne5)
  obtain ⟨_, hclosed, _, _, _, hsquare, _⟩ := E11EightMod48.ElevenEight.forest_rules h
  have hchild (r : ℕ) (hpr : r.Prime) (hr : 3 < r) (hd : r ∣ q+1) : r = 5 := by
    have hrR := hclosed q hqR r hpr (by omega) (by omega) hd
    have hmul := two_mul_le hpr (by omega) pr ne2 hd
    by_contra hn
    have le := hmin r (mem_erase.mpr ⟨hn, hrR⟩)
    omega
  have hno : q ∉ fixedPrimes := by
    intro hm
    have sub : fixedPrimes ⊆ ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ) :=
      by decide +kernel
    exact Finset.disjoint_left.mp hban hqR (sub hm)
  have h25 : ¬25 ∣ q + 1 := by
    intro hd
    have h5d := (by decide : 5 ∣ 25).trans hd
    exact hsquare q hqR 5 (by decide) (by decide) (by decide) h5d hd
  exact ⟨q, hq, hmin, second_prime_choices pr hq5 hq31 hno hchild h25⟩

#print axioms normalized_lower
#print axioms least_residual_prime

end Erdos1052EightPrime
