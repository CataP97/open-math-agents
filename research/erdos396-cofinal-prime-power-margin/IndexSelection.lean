import Mathlib

/-! Pairwise coprime indices with arbitrarily small totient-to-index ratio. -/

namespace Erdos396CyclotomicPowers

open Finset Set

private theorem totient_product_primes (S : Finset ℕ) (hS : ∀ p∈S, p.Prime) :
    (∏ p∈S, p).totient = ∏ p∈S, (p-1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hn ih =>
    have hp := hS p (mem_insert_self _ _)
    have hsub : ∀ q∈S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q∈S, q) := Nat.coprime_prod_right_iff.mpr (fun q hq =>
      (Nat.coprime_primes hp (hsub q hq)).mpr (fun h => hn (h.symm ▸ hq)))
    rw [prod_insert hn, prod_insert hn, Nat.totient_mul hcop, Nat.totient_prime hp, ih hsub]

private theorem one_add_sum_le_prod (S : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p, 0≤f p) :
    1+(∑ p∈S, f p) ≤ ∏ p∈S, (1+f p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hn ih =>
    rw [sum_insert hn, prod_insert hn]
    have hsum : 0 ≤ ∑ q∈S, f q := sum_nonneg (fun q _ => hf q)
    calc
      _ ≤ (1+f p)*(1+∑ q∈S, f q) := by nlinarith [mul_nonneg (hf p) hsum]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by linarith [hf p])

theorem small_totient_avoiding {D : ℕ} (hD : D≠0) (r : ℕ) :
    ∃ e : ℕ, 0<e ∧ e.Coprime D ∧ r*e.totient<e := by
  classical
  let f := indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ)/n)
  let F := D.primeFactors
  have hnonneg (n : ℕ) : 0 ≤ f n := indicator_nonneg (fun _ _ => by positivity) _
  have large : ∃ S : Finset ℕ, (r : ℝ)+(∑ p∈F, f p) < ∑ p∈S, f p := by
    by_contra! h
    exact not_summable_one_div_on_primes (summable_of_sum_le hnonneg h)
  obtain ⟨S, hS⟩ := large
  let T := ((S∪F) \ F).filter Nat.Prime
  have hpr (p : ℕ) (hp : p∈T) : p.Prime := (mem_filter.mp hp).2
  have hno (p : ℕ) (hp : p∈T) : ¬p∣D := fun h =>
    (mem_sdiff.mp (mem_filter.mp hp).1).2 (Nat.mem_primeFactors.mpr ⟨hpr p hp,h,hD⟩)
  have hsum :
      (∑ p∈(S∪F) \ F, f p) + (∑ p∈F, f p) = ∑ p∈S∪F, f p :=
    sum_sdiff subset_union_right
  have hfilter : (∑ p∈T, (1:ℝ)/p) = ∑ p∈(S∪F) \ F, f p := by
    simp only [T, sum_filter, f, indicator_apply, mem_ofPred_eq]
  have hbig := hS.trans_le (sum_le_sum_of_subset_of_nonneg (subset_union_left : S ⊆ S∪F)
    (fun p _ _ => hnonneg p))
  rw [← hsum, ← hfilter] at hbig
  have hlarge : (r : ℝ) < ∑ p∈T, (1:ℝ)/p := by linarith
  let e := ∏ p∈T, p
  have he : 0<e := prod_pos (fun p hp => (hpr p hp).pos)
  have hcop : e.Coprime D :=
    Nat.coprime_prod_left_iff.mpr (fun p hp => (hpr p hp).coprime_iff_not_dvd.mpr (hno p hp))
  have hnum : (e : ℝ) = ∏ p∈T, (p:ℝ) := by simp only [e, Nat.cast_prod]
  have hden : (e.totient : ℝ) = ∏ p∈T, ((p:ℝ)-1) := by
    rw [show e.totient = ∏ p∈T, (p-1) from totient_product_primes T hpr, Nat.cast_prod]
    apply prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (hpr p hp).one_le, Nat.cast_one]
  have hrat : (r : ℝ) < (e : ℝ)/(e.totient : ℝ) := by
    calc
      (r : ℝ) < 1+∑ p∈T, (1:ℝ)/p := by linarith
      _ ≤ ∏ p∈T, (1+(1:ℝ)/p) := one_add_sum_le_prod T _ (fun _ => by positivity)
      _ ≤ ∏ p∈T, (p:ℝ)/((p:ℝ)-1) := by
        apply prod_le_prod (fun _ _ => by positivity)
        intro p hp
        have h1 : (1:ℝ) < p := by exact_mod_cast (hpr p hp).one_lt
        have h0 : 0 < (p:ℝ)-1 := sub_pos.mpr h1
        calc
          _ ≤ 1 + (1:ℝ)/((p:ℝ)-1)  := add_le_add le_rfl
            (one_div_le_one_div_of_le h0 (show (p:ℝ)-1 ≤ (p:ℝ) from sub_le_self _ zero_le_one))
          _ = _ := by field_simp; ring
      _ = (e : ℝ)/(e.totient : ℝ) := by rw [hnum, hden, prod_div_distrib]
  have hpos : (0:ℝ) < (e.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr he
  exact ⟨e, he, hcop, by exact_mod_cast (lt_div_iff₀ hpos).mp hrat⟩

theorem compatible_indices (w r : ℕ) :
    ∃ e : Fin w → ℕ, (∀ i, 0<e i) ∧ Pairwise (Function.onFun Nat.Coprime e) ∧
      ∀ i, r*(e i).totient < e i := by
  classical
  induction w with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun {i} => i.elim0, fun i => i.elim0⟩
  | succ w ih =>
    obtain ⟨e, he, hPair, hRoom⟩ := ih
    let D := ∏ i, e i
    have hD : 0 < D := prod_pos (fun i _ => he i)
    obtain ⟨q, hq, hcop, hsmall⟩ := small_totient_avoiding hD.ne' r
    have hqcp : ∀ i, q.Coprime (e i) :=
      fun i => Nat.coprime_prod_right_iff.mp hcop i (mem_univ i)
    refine ⟨Fin.cons q e, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hq
      · simpa using he j
    · intro i j
      refine Fin.cases ?_ (fun a => ?_) i
      · refine Fin.cases ?_ (fun b => ?_) j
        · exact fun h => (h rfl).elim
        · intro _
          exact hqcp b
      · refine Fin.cases ?_ (fun b => ?_) j
        · intro _
          exact (hqcp a).symm
        · intro h
          exact hPair (fun hab => h (congrArg Fin.succ hab))
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hsmall
      · simpa using hRoom j

#print axioms small_totient_avoiding
#print axioms compatible_indices

end Erdos396CyclotomicPowers
