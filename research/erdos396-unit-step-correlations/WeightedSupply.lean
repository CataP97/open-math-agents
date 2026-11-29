import Erdos396PrimePowerBlocks
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A finite exponential bound for the number of indices with low p-adic supply. -/

namespace Erdos396UnitStepCorrelations

open Finset

private def digitFactor (p r : ℕ) : ℕ :=
  if r = p-1 then 1 else 2

private def weight (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | b+1, n => digitFactor p (n%p) * weight p b (n/p)

private theorem top_digit_supply {p : ℕ} (hp : p.Prime) :
    1 ≤ (p-1).centralBinom.factorization p := by
  have hBound : Nat.log p ((p-1)+(p-1)) < p+p+2 :=
    (Nat.log_le_self _ _).trans_lt (by omega)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hBound]
  apply Finset.card_pos.mpr
  refine ⟨1, mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩, ?_⟩⟩
  have hSmall : p-1 < p := by have := hp.pos; omega
  rw [pow_one, Nat.mod_eq_of_lt hSmall]
  have := hp.two_le
  omega

private theorem supply_weight {p : ℕ} (hp : p.Prime) (b n : ℕ) :
    2^(b-n.centralBinom.factorization p) ≤ weight p b n := by
  induction b generalizing n with
  | zero => simp [weight]
  | succ b ih =>
    have hWrite : p*(n/p)+n%p = n := Nat.div_add_mod n p
    have hBlock := Erdos396PrimePowerBlocks.central_binomial_block hp 1 (n/p) (n%p)
      (by simpa only [pow_one] using Nat.mod_lt n hp.pos)
    rw [pow_one, hWrite] at hBlock
    have hLow : (n/p).centralBinom.factorization p ≤ n.centralBinom.factorization p := by omega
    by_cases hTop : n%p = p-1
    · have hTopVal := top_digit_supply hp
      have hCarry : (n/p).centralBinom.factorization p + 1 ≤
          n.centralBinom.factorization p := by rw [hTop] at hBlock; omega
      have hExponent : b+1-n.centralBinom.factorization p ≤
          b-(n/p).centralBinom.factorization p := by omega
      simpa only [weight, digitFactor, if_pos hTop, one_mul] using
        (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hExponent).trans (ih (n/p))
    · have hExponent : b+1-n.centralBinom.factorization p ≤
          b-(n/p).centralBinom.factorization p+1 := by omega
      calc
        _ ≤ 2^(b-(n/p).centralBinom.factorization p+1) :=
          Nat.pow_le_pow_right (by decide) hExponent
        _ = 2*2^(b-(n/p).centralBinom.factorization p) := pow_succ' _ _
        _ ≤ _ := by simpa only [weight, digitFactor, if_neg hTop] using
          Nat.mul_le_mul_left 2 (ih (n/p))

private theorem digit_mass {p : ℕ} (hp : 0 < p) :
    ∑ r ∈ range p, digitFactor p r = 2*p-1 := by
  have hTop : p-1 ∈ range p := mem_range.mpr (by omega)
  have hErase : ∑ r ∈ (range p).erase (p-1), digitFactor p r = (p-1)*2 := by
    calc
      _ = ∑ _r ∈ (range p).erase (p-1), (2:ℕ) := by
        apply sum_congr rfl
        intro r hr
        exact if_neg (mem_erase.mp hr).1
      _ = _ := by simp [sum_const, card_erase_of_mem hTop]
  have hAt : digitFactor p (p-1) = 1 := if_pos rfl
  rw [← sum_erase_add _ _ hTop, hErase, hAt]
  omega

private theorem sum_weight {p : ℕ} (hp : 0 < p) (b : ℕ) :
    ∑ n ∈ range (p^b), weight p b n = (2*p-1)^b := by
  induction b with
  | zero => simp [weight]
  | succ b ih =>
    have hPair :
        ∑ n ∈ range (p^(b+1)), weight p (b+1) n =
          ∑ x ∈ (range (p^b) ×ˢ range p), weight p b x.1 * digitFactor p x.2 := by
      apply sum_bij (fun n _ => (n/p,n%p))
      · intro n hn
        refine mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr (Nat.mod_lt n hp)⟩
        exact (Nat.div_lt_iff_lt_mul hp).mpr (by simpa only [pow_succ] using mem_range.mp hn)
      · intro n _ m _ h
        have hDiv := congrArg Prod.fst h
        have hMod := congrArg Prod.snd h
        exact (Nat.div_add_mod n p).symm.trans
          ((congrArg₂ (fun q r => p*q+r) hDiv hMod).trans (Nat.div_add_mod m p))
      · intro x hx
        obtain ⟨hq,hr⟩ := mem_product.mp hx
        have hq' := mem_range.mp hq
        have hr' := mem_range.mp hr
        have hN : p*x.1+x.2 < p^(b+1) := by
          rw [pow_succ']
          calc
            _ < p*x.1+p := Nat.add_lt_add_left hr' _
            _ = p*(x.1+1) := by rw [Nat.mul_add, Nat.mul_one]
            _ ≤ _ := Nat.mul_le_mul_left _ hq'
        refine ⟨p*x.1+x.2, mem_range.mpr hN, ?_⟩
        apply Prod.ext
        · change (p*x.1+x.2)/p = x.1
          rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hr', add_zero]
        · change (p*x.1+x.2)%p = x.2
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr']
      · intro n _
        exact Nat.mul_comm _ _
    rw [hPair, Finset.sum_product]
    simp only [← Finset.mul_sum, digit_mass hp, ← Finset.sum_mul, ih, pow_succ]

/-- On a complete base-p block, low supply forces large weight. -/
theorem weighted_supply_bound {p : ℕ} (hp : p.Prime) (b k : ℕ) :
    2^(b-k) * ((range (p^b)).filter fun n => n.centralBinom.factorization p < k).card ≤
      (2*p-1)^b := by
  let low := (range (p^b)).filter fun n => n.centralBinom.factorization p < k
  calc
    _ = ∑ _n ∈ low, 2^(b-k) := by simp [low, Nat.mul_comm]
    _ ≤ ∑ n ∈ low, weight p b n := by
      apply sum_le_sum
      intro n hn
      have hSupply := (mem_filter.mp hn).2
      have hPow : b-k ≤ b-n.centralBinom.factorization p := by omega
      exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hPow).trans (supply_weight hp b n)
    _ ≤ ∑ n ∈ range (p^b), weight p b n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := sum_weight hp.pos b

#print axioms weighted_supply_bound

end Erdos396UnitStepCorrelations
