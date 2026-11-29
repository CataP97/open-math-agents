import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib.Tactic

/-! Rational certificates for the binary valuation ledger in Erdős 1052. -/

namespace Erdos1052SmallBinary

open Finset Nat
open OMA.R_Erdos1052_erdos_1052_R1

def unitRatio (p e : ℕ) : ℚ :=
  if e = 0 then 1 else 1 + 1 / (p : ℚ)^e

def binaryCost (p e : ℕ) : ℕ :=
  if e = 0 then 0 else (1 + p^e).factorization 2

def repeated (e : ℕ) : ℕ :=
  if 2 ≤ e then 1 else 0

def smallPrimes : Finset ℕ :=
  {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47}

private theorem smallPrimes_spec {p : ℕ} (hp : p ∈ smallPrimes) :
    p.Prime ∧ p ≠ 2 := by
  have hBound : p < 53 := by simp [smallPrimes] at hp; omega
  have hCheck : ∀ q : Fin 53, q.val ∈ smallPrimes → q.val.Prime ∧ q.val ≠ 2 := by
    decide
  exact hCheck ⟨p, hBound⟩ hp

private theorem large_of_not_small {p : ℕ} (hp : p.Prime) (hOdd : p ≠ 2)
    (hSmall : p ∉ smallPrimes) : 53 ≤ p := by
  by_contra! h
  have hCheck : ∀ q : Fin 53, q.val.Prime → q.val ≠ 2 → q.val ∈ smallPrimes := by
    decide
  exact hSmall (hCheck ⟨p, h⟩ hp hOdd)

def simpleCap (p : ℕ) (R : ℚ) : ℚ :=
  (1 + 1 / (p : ℚ)) / R^((1 + p).factorization 2)

def repeatCap (p : ℕ) (R Q : ℚ) : ℚ :=
  (1 + 1 / (p : ℚ)^2) / (R * Q)

def localCap (p minimum : ℕ) (R Q : ℚ) : ℚ :=
  if minimum = 0 then max 1 (max (simpleCap p R) (repeatCap p R Q))
  else if minimum = 1 then max (simpleCap p R) (repeatCap p R Q)
  else repeatCap p R Q

def reserve (a p : ℕ) (R Q : ℚ) : ℚ :=
  if p ∈ smallPrimes then localCap p ((1 + 2^a).factorization p) R Q else 1

private theorem binary_cost_positive {p e : ℕ} (hp : p.Prime) (hOdd : p ≠ 2) (he : e ≠ 0) :
    1 ≤ binaryCost p e := by
  have hPow : Odd (p^e) := (hp.odd_of_ne_two hOdd).pow
  obtain ⟨k, hk⟩ := hPow
  have hDiv : 2 ∣ 1 + p^e := ⟨k+1, by rw [hk]; omega⟩
  simp only [binaryCost, he, if_false]
  exact Nat.prime_two.factorization_pos_of_dvd (by positivity) hDiv

private theorem repeated_ratio_bound {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    unitRatio p e ≤ 1 + 1 / (p : ℚ)^2 := by
  have hBase : (1 : ℚ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hPow : (p : ℚ)^2 ≤ (p : ℚ)^e := pow_le_pow_right₀ hBase he
  have hPos : (0 : ℚ) < (p : ℚ)^2 := by positivity
  rw [unitRatio, if_neg (by omega)]
  exact add_le_add (le_refl (1 : ℚ)) (one_div_le_one_div_of_le hPos hPow)

set_option maxHeartbeats 2000000 in
/-- A prime power satisfies the rational price bound once its exponent is
at least the exponent supplied by the even factor. -/
theorem local_price_bound {a p e : ℕ} {R Q : ℚ} (hp : p.Prime) (hOdd : p ≠ 2)
    (hR : 1 ≤ R) (hQ : 0 < Q)
    (hTailSimple : 1 + 1 / (53 : ℚ) ≤ R)
    (hTailRepeat : 1 + 1 / (53 : ℚ)^2 ≤ R * Q)
    (hMin : (1 + 2^a).factorization p ≤ e) :
    unitRatio p e ≤ R^(binaryCost p e) * Q^(repeated e) * reserve a p R Q := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hPpos : (0 : ℚ) < p := by exact_mod_cast hp.pos
  by_cases hSmall : p ∈ smallPrimes
  · rw [reserve, if_pos hSmall]
    by_cases hZero : e = 0
    · subst e
      have h0 : (1 + 2^a).factorization p = 0 := by omega
      simp [unitRatio, binaryCost, repeated, h0, localCap]
    · by_cases hOne : e = 1
      · subst e
        have hLocal : simpleCap p R ≤ localCap p ((1 + 2^a).factorization p) R Q := by
          unfold localCap
          split
          · exact (le_max_left _ _).trans (le_max_right _ _)
          · split
            · exact le_max_left _ _
            · omega
        have hScaled := (div_le_iff₀ (pow_pos hRpos ((1+p).factorization 2))).1 hLocal
        simpa [simpleCap, unitRatio, binaryCost, repeated, mul_comm] using hScaled
      · have he : 2 ≤ e := by omega
        have hLocal : repeatCap p R Q ≤ localCap p ((1 + 2^a).factorization p) R Q := by
          unfold localCap
          split
          · exact (le_max_right _ _).trans (le_max_right _ _)
          · split
            · exact le_max_right _ _
            · exact le_rfl
        let cap := localCap p ((1 + 2^a).factorization p) R Q
        have hCap : 0 ≤ cap := le_trans (by unfold repeatCap; positivity) hLocal
        have hRcost : R ≤ R ^ binaryCost p e := by
          simpa only [pow_one] using
            pow_le_pow_right₀ hR (binary_cost_positive hp hOdd hZero)
        have hLocalDiv : (1 + 1 / (p : ℚ)^2) / (R * Q) ≤ cap := hLocal
        have hScaled : 1 + 1 / (p : ℚ)^2 ≤ (R * Q) * cap :=
          ((div_le_iff₀ (mul_pos hRpos hQ)).1 hLocalDiv).trans_eq (mul_comm cap (R * Q))
        have hEnlarge : (R * Q) * cap ≤ (R ^ binaryCost p e * Q) * cap :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRcost hQ.le) hCap
        rw [repeated, if_pos he, pow_one]
        exact (repeated_ratio_bound hp he).trans (hScaled.trans hEnlarge)
  · rw [reserve, if_neg hSmall, mul_one]
    have hLarge : (53 : ℚ) ≤ p := by exact_mod_cast large_of_not_small hp hOdd hSmall
    by_cases hZero : e = 0
    · simp [hZero, unitRatio, binaryCost, repeated]
    · have hCost : R ≤ R ^ binaryCost p e := by
        simpa only [pow_one] using pow_le_pow_right₀ hR (binary_cost_positive hp hOdd hZero)
      by_cases hOne : e = 1
      · subst e
        have hInv : 1 / (p : ℚ) ≤ 1 / (53 : ℚ) :=
          one_div_le_one_div_of_le (by decide : (0 : ℚ) < 53) hLarge
        have hLeft : unitRatio p 1 = 1 + 1 / (p : ℚ) := by simp [unitRatio]
        have hRep : repeated 1 = 0 := by decide
        rw [hLeft, hRep, pow_zero, mul_one]
        exact (add_le_add (le_refl (1 : ℚ)) hInv).trans (hTailSimple.trans hCost)
      · have he : 2 ≤ e := by omega
        have hPower : (53 : ℚ)^2 ≤ (p : ℚ)^2 := pow_le_pow_left₀ (by decide) hLarge _
        rw [repeated, if_pos he, pow_one]
        calc
          _ ≤ 1 + 1 / (p : ℚ)^2 := repeated_ratio_bound hp he
          _ ≤ 1 + 1 / (53 : ℚ)^2 :=
            add_le_add (le_refl (1 : ℚ))
              (one_div_le_one_div_of_le (by decide : (0 : ℚ) < 53^2) hPower)
          _ ≤ R * Q := hTailRepeat
          _ ≤ _ := mul_le_mul_of_nonneg_right hCost hQ.le

theorem two_mem_primeFactors {n a : ℕ} (hn0 : n ≠ 0) (ha : n.factorization 2 = a)
    (hPos : 0 < a) : 2 ∈ n.primeFactors := by
  have hDiv := (Nat.prime_two.pow_dvd_iff_le_factorization (k := 1) hn0).mpr (by omega)
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by simpa using hDiv, hn0⟩

theorem seed_exponent_le {n a p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 = a) (hTwo : 2 ∈ n.primeFactors) (hp : p.Prime) (hp2 : p ≠ 2) :
    (1 + 2^a).factorization p ≤ n.factorization p := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hSeed : 1 + 2^a ∣ 2*n := by
    rw [← prod_eq_two_mul hn, ← ha]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q^n.factorization q) hTwo
  have hPow := (hp.pow_dvd_iff_le_factorization (by positivity : 1 + 2^a ≠ 0)).mpr
    (le_rfl : (1 + 2^a).factorization p ≤ (1 + 2^a).factorization p)
  have hLe := (hp.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hn0)).mp
    (hPow.trans hSeed)
  have hZero : (2 : ℕ).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hd => hp2
      (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hp.ne_one))
  simpa [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, Finsupp.add_apply, hZero] using hLe

/-- The odd components must supply exactly the remaining abundance ratio. -/
theorem odd_abundance_product {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 = a) (hPos : 0 < a) :
    (∏ p ∈ n.primeFactors.erase 2, unitRatio p (n.factorization p)) =
      2^(a+1) / (1 + (2 : ℚ)^a) := by
  classical
  have hn0 : n ≠ 0 := hn.2.ne'
  have hTwo := two_mem_primeFactors hn0 ha hPos
  have hP : (∏ p ∈ n.primeFactors, (1 + (p : ℚ)^n.factorization p)) = 2 * n := by
    exact_mod_cast prod_eq_two_mul hn
  have hF : (∏ p ∈ n.primeFactors, (p : ℚ)^n.factorization p) = n := by
    exact_mod_cast prod_primeFactors_pow_self hn0
  have hFull : (∏ p ∈ n.primeFactors, unitRatio p (n.factorization p)) = 2 := by
    calc
      _ = ∏ p ∈ n.primeFactors, (1 + (p : ℚ)^n.factorization p) / (p : ℚ)^n.factorization p := by
        apply prod_congr rfl
        intro p hp
        have hPrime := Nat.prime_of_mem_primeFactors hp
        have hE := hPrime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
        have hPpos : (0 : ℚ) < p := by exact_mod_cast hPrime.pos
        rw [unitRatio, if_neg hE.ne', add_div, div_self (pow_pos hPpos _).ne', add_comm]
      _ = _ := by
        rw [prod_div_distrib, hP, hF]
        exact mul_div_cancel_right₀ _ (by exact_mod_cast hn0)
  have hTwoGone : 2 ∉ n.primeFactors.erase 2 := by simp
  rw [← insert_erase hTwo, prod_insert hTwoGone, ha, unitRatio, if_neg hPos.ne'] at hFull
  have hPow : (0 : ℚ) < 2^a := by positivity
  have hD : (1 + (2 : ℚ)^a) ≠ 0 := by positivity
  have hLeft : (1 + 1 / (2 : ℚ)^a) * (2 : ℚ)^a = 1 + 2^a := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ hPow.ne', add_comm]
  have hFull' : (1 + 1 / (2 : ℚ)^a) *
      (∏ p ∈ n.primeFactors.erase 2, unitRatio p (n.factorization p)) = 2 := by
    simpa only [Nat.cast_ofNat] using hFull
  apply (eq_div_iff hD).mpr
  calc
    _ = ((1 + 1 / (2 : ℚ)^a) *
        (∏ p ∈ n.primeFactors.erase 2, unitRatio p (n.factorization p))) * (2 : ℚ)^a := by
      rw [← hLeft]
      ring
    _ = 2 * (2 : ℚ)^a := by rw [hFull']
    _ = _ := by rw [pow_succ, mul_comm]

/-- Multiply the local reserves over the small primes. The binary sum and
the two compulsory repetitions account for the remaining factors. -/
theorem price_certificate {n a : ℕ} {S : Finset ℕ} {R Q : ℚ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : n.factorization 2 = a) (hPos : 0 < a)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (hRepeated : 2 ≤ S.card)
    (hLedger : a+1 = ∑ p ∈ n.primeFactors.erase 2, (1 + p^n.factorization p).factorization 2)
    (hR : 1 ≤ R) (hQ : 0 < Q) (hQle : Q ≤ 1)
    (hTailSimple : 1 + 1 / (53 : ℚ) ≤ R)
    (hTailRepeat : 1 + 1 / (53 : ℚ)^2 ≤ R * Q) :
    2^(a+1) / (1 + (2 : ℚ)^a) ≤
      R^(a+1) * Q^2 * (∏ p ∈ smallPrimes, reserve a p R Q) := by
  classical
  let T := n.primeFactors.erase 2
  let U := T ∪ smallPrimes
  let e := n.factorization
  have hn0 : n ≠ 0 := hn.2.ne'
  have hTwo := two_mem_primeFactors hn0 ha hPos
  have hSub : T ⊆ U := subset_union_left
  have hPrime (p : ℕ) (hp : p ∈ U) : p.Prime ∧ p ≠ 2 := by
    rcases mem_union.mp hp with ht | hk
    · exact ⟨Nat.prime_of_mem_primeFactors (mem_erase.mp ht).2, (mem_erase.mp ht).1⟩
    · exact smallPrimes_spec hk
  have hZero (p : ℕ) (hp : p ∈ U) (ht : p ∉ T) : e p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact ht (mem_erase.mpr ⟨(hPrime p hp).2,
      Nat.mem_primeFactors.mpr ⟨(hPrime p hp).1, hd, hn0⟩⟩)
  have hOddProduct : 2^(a+1) / (1 + (2 : ℚ)^a) = ∏ p ∈ U, unitRatio p (e p) := by
    rw [← odd_abundance_product hn ha hPos]
    have hOne (p : ℕ) (hp : p ∈ U) (ht : p ∉ T) : unitRatio p (e p) = 1 := by
      rw [hZero p hp ht]
      simp [unitRatio]
    exact prod_subset hSub hOne
  have hBitSum : (∑ p ∈ U, binaryCost p (e p)) = a+1 := by
    have zeroCost (p : ℕ) (hp : p ∈ U) (ht : p ∉ T) : binaryCost p (e p) = 0 := by
      simp [binaryCost, hZero p hp ht]
    rw [← sum_subset hSub zeroCost]
    calc
      _ = ∑ p ∈ T, (1 + p^e p).factorization 2 := by
        apply sum_congr rfl
        intro p hp
        have hf : 0 < e p :=
          (Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2).factorization_pos_of_dvd
            hn0 (Nat.dvd_of_mem_primeFactors (mem_erase.mp hp).2)
        simp [binaryCost, hf.ne']
      _ = _ := hLedger.symm
  have hRepeatedSet : T.filter (fun p => 2 ≤ e p) = S := by
    ext p
    constructor
    · intro h
      obtain ⟨ht, he⟩ := mem_filter.mp h
      obtain ⟨hp2, hpMem⟩ := mem_erase.mp ht
      have hp := Nat.prime_of_mem_primeFactors hpMem
      exact (hS p).mpr ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn0).mpr he⟩
    · intro h
      obtain ⟨hp, hp2, hd⟩ := (hS p).mp h
      have he := (hp.pow_dvd_iff_le_factorization hn0).mp hd
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hp2,
        Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_pow_self _ (by decide)) hd, hn0⟩⟩, he⟩
  have hRepeatSum : (∑ p ∈ U, repeated (e p)) = S.card := by
    rw [← sum_subset hSub (fun p hp ht => by simp [repeated, hZero p hp ht])]
    simp [repeated, sum_boole, hRepeatedSet]
  have hReserve : (∏ p ∈ U, reserve a p R Q) = ∏ p ∈ smallPrimes, reserve a p R Q :=
    (prod_subset (show smallPrimes ⊆ U from subset_union_right)
      (fun p _ hp => by simp [reserve, hp])).symm
  have hReserveNonnegative : 0 ≤ ∏ p ∈ smallPrimes, reserve a p R Q := by
    apply prod_nonneg
    intro p hp
    have hpp : (0 : ℚ) < p := by exact_mod_cast (smallPrimes_spec hp).1.pos
    have hRp : 0 < R := zero_lt_one.trans_le hR
    simp only [reserve, if_pos hp, localCap, simpleCap, repeatCap]
    split <;> positivity
  have hRepeatPower : Q^S.card ≤ Q^2 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hRepeated
    rw [hk, pow_add]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hQ.le hQle) (pow_nonneg hQ.le _)).trans_eq
      (mul_one _)
  rw [hOddProduct]
  calc
    _ ≤ ∏ p ∈ U, (R^binaryCost p (e p) * Q^repeated (e p)) * reserve a p R Q := by
      apply prod_le_prod
      · intro p hp
        have hpp : (0 : ℚ) < p := by exact_mod_cast (hPrime p hp).1.pos
        unfold unitRatio
        split <;> positivity
      · intro p hp
        obtain ⟨hpP, hp2⟩ := hPrime p hp
        exact local_price_bound hpP hp2 hR hQ hTailSimple hTailRepeat
          (seed_exponent_le hn ha hTwo hpP hp2)
    _ = R^(a+1) * Q^S.card * (∏ p ∈ smallPrimes, reserve a p R Q) := by
      rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum,
        hBitSum, hRepeatSum, hReserve]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hRepeatPower (pow_nonneg (zero_le_one.trans hR) _))
      hReserveNonnegative

#print axioms price_certificate

end Erdos1052SmallBinary
