import BalanceForest
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Effective uniform reciprocal and product tails. -/

namespace Erdos1052FixedCoreLeaves

open Finset

private theorem prime_count_add (L j : ℕ) :
    ((range (L+j)).filter Nat.Prime).card ≤ ((range L).filter Nat.Prime).card+j := by
  let small := (range L).filter Nat.Prime
  let large := (range (L+j)).filter Nat.Prime
  have hRange : range L ⊆ range (L+j) := range_subset_range.mpr (by omega)
  have hFilter : small ⊆ large := by
    intro p hp
    obtain ⟨hpRange,hpPrime⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hRange hpRange,hpPrime⟩
  have hDiff : large \ small ⊆ range (L+j) \ range L := by
    intro p hp
    obtain ⟨hpLarge,hpSmall⟩ := mem_sdiff.mp hp
    obtain ⟨hpRange,hpPrime⟩ := mem_filter.mp hpLarge
    exact mem_sdiff.mpr ⟨hpRange,fun h => hpSmall (mem_filter.mpr ⟨h,hpPrime⟩)⟩
  have hLe := card_le_card hDiff
  rw [card_sdiff_of_subset hFilter, card_sdiff_of_subset hRange, card_range, card_range] at hLe
  have hCard := card_le_card hFilter
  change large.card ≤ small.card+j
  omega

private theorem log_mul_two_pow (m j : ℕ) (hm : m ≠ 0) :
    Nat.log 2 (m*2^j) = Nat.log 2 m+j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,←mul_assoc,
      Nat.log_mul_base Nat.one_lt_two (Nat.mul_ne_zero hm (pow_ne_zero _ (by decide))),
      ih]
    omega

theorem prime_exponents_dyadic (A j : ℕ) :
    (primeExponentsThrough (2*(2^j*A))).card ≤ (primeExponentsThrough (2*A)).card+j := by
  let L := Nat.log 2 (2*A+1)+1
  have hPow : 1 ≤ (2:ℕ)^j := Nat.one_le_pow _ _ (by decide)
  have hBound : 2*(2^j*A)+1 ≤ (2*A+1)*2^j := by
    rw [Nat.add_mul,one_mul,show 2*A*2^j=2*(2^j*A) by ring]
    omega
  have hLog := Nat.log_mono_right (b := 2) hBound
  rw [log_mul_two_pow _ _ (Nat.succ_ne_zero _)] at hLog
  have hSub : primeExponentsThrough (2*(2^j*A)) ⊆ (range (L+j)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hIn,hPrime⟩ := mem_filter.mp hp
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_,hPrime⟩
    have hLt := mem_range.mp hIn
    refine hLt.trans_le ?_
    change Nat.log 2 (2*(2^j*A)+1)+1 ≤ Nat.log 2 (2*A+1)+1+j
    rw [Nat.add_right_comm _ 1 j]
    exact Nat.add_le_add_right hLog 1
  exact (card_le_card hSub).trans (prime_count_add L j)

noncomputable def reciprocalMass (T : Finset ℕ) : ℝ :=
  ∑ q ∈ T, (1:ℝ)/(q:ℝ)

private theorem shell_mass_card (S : Finset ℕ) {A : ℕ} (hA : 0<A) :
    reciprocalMass (shell S A) ≤ ((shell S A).card:ℝ)/A := by
  unfold reciprocalMass
  calc
    _ ≤ ∑ q ∈ shell S A, (1:ℝ)/A := by
      apply sum_le_sum
      intro q hq
      have hqA : A≤q := (mem_filter.mp hq).2.1.le
      exact one_div_le_one_div_of_le (by exact_mod_cast hA) (by exact_mod_cast hqA)
    _ = _ := by simp [div_eq_mul_inv]

private def truncation (S : Finset ℕ) (A J : ℕ) : Finset ℕ :=
  S.filter fun q => A<q ∧ q≤2^J*A

private theorem mass_succ (S : Finset ℕ) (A J : ℕ) :
    reciprocalMass (truncation S A (J+1)) =
      reciprocalMass (truncation S A J) + reciprocalMass (shell S (2^J*A)) := by
  have hPow : 1 ≤ (2:ℕ)^J := Nat.one_le_pow _ _ (by decide)
  have hAX : A ≤ 2^J*A := by simpa using Nat.mul_le_mul_right A hPow
  have hSet : truncation S A (J+1) = truncation S A J ∪ shell S (2^J*A) := by
    ext q
    have hDouble : 2^(J+1)*A=2*(2^J*A) := by rw [pow_succ]; ring
    simp only [truncation,shell,mem_filter,mem_union,hDouble]
    let X := 2^J*A
    change (q∈S ∧ A<q ∧ q≤2*X) ↔
      (q∈S ∧ A<q ∧ q≤X) ∨ (q∈S ∧ X<q ∧ q≤2*X)
    constructor
    · rintro ⟨hq,hLow,hHigh⟩
      by_cases hCut : q≤X
      · exact Or.inl ⟨hq,hLow,hCut⟩
      · exact Or.inr ⟨hq,Nat.lt_of_not_ge hCut,hHigh⟩
    · rintro (⟨hq,hLow,hCut⟩ | ⟨hq,hCut,hHigh⟩)
      · exact ⟨hq,hLow,hCut.trans (by omega)⟩
      · exact ⟨hq,hAX.trans_lt hCut,hHigh⟩
  have hDisjoint : Disjoint (truncation S A J) (shell S (2^J*A)) := by
    apply disjoint_left.mpr
    intro q h₁ h₂
    exact (not_lt_of_ge ((mem_filter.mp h₁).2.2)) ((mem_filter.mp h₂).2.1)
  simp only [hSet,reciprocalMass,sum_union hDisjoint]

private theorem cumulative_bound {S : Finset ℕ} {A K : ℕ} (hA : 0<A)
    (hCard : ∀ j : ℕ, (shell S (2^j*A)).card ≤ K+j) (J : ℕ) :
    (A:ℝ)*reciprocalMass (truncation S A J) ≤
      2*((K:ℝ)+1)-2*((K:ℝ)+(J:ℝ)+1)/(2:ℝ)^J := by
  have hAReal : 0 < (A:ℝ) := by exact_mod_cast hA
  induction J with
  | zero =>
    have hEmpty : truncation S A 0 = ∅ := by simp [truncation]
    simp [hEmpty,reciprocalMass]
  | succ J ih =>
    have hX : 0 < 2^J*A := Nat.mul_pos (by positivity) hA
    have hXReal : 0 < ((2^J*A:ℕ):ℝ) := by exact_mod_cast hX
    have hCardReal : ((shell S (2^J*A)).card:ℝ) ≤ (K:ℝ)+(J:ℝ) := by
      exact_mod_cast hCard J
    have hShell : (A:ℝ)*reciprocalMass (shell S (2^J*A)) ≤ ((K:ℝ)+(J:ℝ))/(2:ℝ)^J := by
      calc
        _ ≤ (A:ℝ)*(((shell S (2^J*A)).card:ℝ)/((2^J*A:ℕ):ℝ)) :=
          mul_le_mul_of_nonneg_left (shell_mass_card S hX) hAReal.le
        _ ≤ (A:ℝ)*(((K:ℝ)+(J:ℝ))/((2^J*A:ℕ):ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hCardReal hXReal.le) hAReal.le
        _ = _ := by
          push_cast
          field_simp
    rw [mass_succ,mul_add]
    calc
      _ ≤ (2*((K:ℝ)+1)-2*((K:ℝ)+(J:ℝ)+1)/(2:ℝ)^J) + ((K:ℝ)+(J:ℝ))/(2:ℝ)^J :=
        add_le_add ih hShell
      _ = _ := by
        push_cast
        rw [pow_succ]
        field_simp
        ring

/-- A fixed repeated-prime core gives a uniform effective reciprocal tail. -/
theorem reciprocal_tail {c a u : ℕ} {S : Finset ℕ} {A : ℕ} (hA : 0<A) (hc : c ≠ 0)
    (hS : ∀ p ∈ S, p.Prime ∧ p≠2 ∧ ¬p∣2^a*c)
    (hEq : u*(∏ q ∈ S, (q+1))=(2*(2^a*c))*(∏ q ∈ S, q)) :
    reciprocalMass (S.filter fun q => A<q) ≤
      2*((primeExponentsThrough (2*A)).card+c.primeFactorsList.length+1:ℝ)/A := by
  let K := (primeExponentsThrough (2*A)).card+c.primeFactorsList.length
  have hCard (j : ℕ) : (shell S (2^j*A)).card ≤ K+j := by
    have hb := balanced_shell_card (2^j*A) hc hS hEq
    have hEx := prime_exponents_dyadic A j
    dsimp [K]
    omega
  let J := S.sup id
  have hBound (q : ℕ) (hq : q ∈ S) : q ≤ 2^J*A := by
    have hJ : q≤J := Finset.le_sup (f := id) hq
    exact hJ.trans (J.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hA))
  have hTail : truncation S A J = S.filter (fun q => A<q) := by
    ext q
    simp only [truncation,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,hBound q h.1⟩⟩
  have hMass := cumulative_bound hA hCard J
  rw [hTail] at hMass
  have hBounded : (A:ℝ)*reciprocalMass (S.filter fun q => A<q) ≤ 2*((K:ℝ)+1) :=
    hMass.trans (sub_le_self _ (by positivity))
  exact (le_div_iff₀ (by exact_mod_cast hA : 0 < (A:ℝ))).mpr (by
    simpa [K,mul_comm] using hBounded)

/-- The corresponding product tail is bounded by the exponential of the same estimate. -/
theorem product_tail {c a u : ℕ} {S : Finset ℕ} {A : ℕ} (hA : 0<A) (hc : c ≠ 0)
    (hS : ∀ p ∈ S, p.Prime ∧ p≠2 ∧ ¬p∣2^a*c)
    (hEq : u*(∏ q ∈ S, (q+1))=(2*(2^a*c))*(∏ q ∈ S, q)) :
    (∏ q ∈ S.filter (fun q => A<q), ((1:ℝ)+1/(q:ℝ))) ≤
      Real.exp (2*((primeExponentsThrough (2*A)).card+c.primeFactorsList.length+1:ℝ)/A) := by
  calc
    _ ≤ ∏ q ∈ S.filter (fun q => A<q), Real.exp (1/(q:ℝ)) :=
      prod_le_prod (fun _ _ => by positivity) (fun q _ => by
        simpa only [add_comm] using Real.add_one_le_exp (1/(q:ℝ)))
    _ = Real.exp (reciprocalMass (S.filter fun q => A<q)) := by rw [reciprocalMass,Real.exp_sum]
    _ ≤ _ := Real.exp_le_exp.mpr (reciprocal_tail hA hc hS hEq)

#print axioms Erdos1052FixedCoreLeaves.reciprocal_tail
#print axioms Erdos1052FixedCoreLeaves.product_tail

end Erdos1052FixedCoreLeaves
