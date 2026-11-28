import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative counts for the simple-prime support of Erdős 1052. -/

namespace Erdos1052ShiftSupport

open Finset

def ShiftLeaf (S : Finset ℕ) (q : ℕ) : Prop :=
  ∀ p ∈ S, ¬ p ∣ 1+q

private theorem divides_balance_of_shift {A c q d : ℕ} {S : Finset ℕ}
    (hBalance : (∏ p ∈ S, (1+p)) ∣ (2^A*c)*(∏ p ∈ S, p))
    (hq : q ∈ S) (hd : d ∣ 1+q) : d ∣ (2^A*c)*(∏ p ∈ S, p) :=
  (hd.trans (Finset.dvd_prod_of_mem (fun p => 1+p) hq)).trans hBalance

private theorem support_prime_not_square {A c p : ℕ} {S : Finset ℕ}
    (hP : ∀ q ∈ S, q.Prime ∧ 3 ≤ q ∧ ¬ q ∣ c) (hp : p ∈ S) :
    ¬ p^2 ∣ (2^A*c)*(∏ q ∈ S, q) := by
  have hpPrime := (hP p hp).1
  have hpThree := (hP p hp).2.1
  have hTwo : p.Coprime 2 := (Nat.coprime_primes hpPrime Nat.prime_two).mpr (by omega)
  have hC : p.Coprime c := hpPrime.coprime_iff_not_dvd.mpr (hP p hp).2.2
  have hPr : p.Coprime (∏ q ∈ S.erase p, q) := Nat.coprime_prod_right_iff.mpr (fun q hq =>
    (Nat.coprime_primes hpPrime (hP q (mem_erase.mp hq).2).1).mpr (mem_erase.mp hq).1.symm)
  have hRest : p.Coprime ((2^A*c)*(∏ q ∈ S.erase p, q)) :=
    ((hTwo.pow_right A).mul_right hC).mul_right hPr
  intro hSquare
  have hSplit : (2^A*c)*(∏ q ∈ S, q) =
      p*((2^A*c)*(∏ q ∈ S.erase p, q)) := by
    rw [← Finset.mul_prod_erase S (fun q => q) hp]
    ring
  rw [hSplit,pow_two] at hSquare
  exact (hpPrime.coprime_iff_not_dvd.mp hRest)
    (Nat.dvd_of_mul_dvd_mul_left hpPrime.pos hSquare)

/-- A simple prime can divide the shifts of at most one simple prime. -/
theorem unique_shift_parent {A c p q r : ℕ} {S : Finset ℕ}
    (hP : ∀ t ∈ S, t.Prime ∧ 3 ≤ t ∧ ¬ t ∣ c)
    (hBalance : (∏ t ∈ S, (1+t)) ∣ (2^A*c)*(∏ t ∈ S,t))
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    (hqd : p ∣ 1+q) (hrd : p ∣ 1+r) : q = r := by
  by_contra hne
  have hr' : r ∈ S.erase q := mem_erase.mpr ⟨fun h => hne h.symm,hr⟩
  have hSq : p^2 ∣ ∏ t ∈ S, (1+t) := by
    rw [← Finset.mul_prod_erase S (fun t => 1+t) hq,
      ← Finset.mul_prod_erase (S.erase q) (fun t => 1+t) hr', ←mul_assoc, pow_two]
    exact (mul_dvd_mul hqd hrd).mul_right _
  exact support_prime_not_square hP hp (hSq.trans hBalance)

/-- The odd part of a terminal shift divides the fixed core. -/
theorem leaf_odd_part_dvd {A c q : ℕ} {S : Finset ℕ}
    (hP : ∀ t ∈ S, t.Prime)
    (hBalance : (∏ t ∈ S, (1+t)) ∣ (2^A*c)*(∏ t ∈ S,t))
    (hq : q ∈ S) (hleaf : ShiftLeaf S q) :
    ordCompl[2] (1+q) ∣ c := by
  let d := ordCompl[2] (1+q)
  have hD : d ∣ 1+q := Nat.ordCompl_dvd _ _
  have hd2 : d.Coprime 2 :=
    (Nat.coprime_ordCompl Nat.prime_two (by omega : 1+q ≠ 0)).symm
  have hdp : d.Coprime (∏ t ∈ S,t) := Nat.coprime_prod_right_iff.mpr (fun t ht =>
    ((hP t ht).coprime_iff_not_dvd.mpr (fun h => hleaf t ht (h.trans hD))).symm)
  have hC := (hd2.pow_right A).mul_right hdp
  have hR := divides_balance_of_shift hBalance hq hD
  apply hC.dvd_of_dvd_mul_left
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hR

private theorem shift_growth {q p : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hd : p ∣ 1+q) :
    p < q ∧ 2*(p-1) ≤ q-1 := by
  obtain ⟨k,hk⟩ := hq.odd_of_ne_two (by omega)
  have h2 : 2 ∣ 1+q := ⟨k+1,by omega⟩
  have hC : (2 : ℕ).Coprime p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have hGrow := Nat.le_of_dvd (show 0 < 1+q by omega) (hC.mul_dvd_of_dvd_of_dvd h2 hd)
  omega

private noncomputable def chosenChild (S : Finset ℕ) (q : ℕ) : ℕ := by
  classical
  exact if h : ∃ p ∈ S, p ∣ 1+q then Classical.choose h else q

private theorem chosenChild_cases {S : Finset ℕ} {q : ℕ}
    (hP : ∀ p ∈ S,p.Prime ∧ 3 ≤ p) (hq : q ∈ S) :
    (ShiftLeaf S q ∧ chosenChild S q = q) ∨
      (chosenChild S q ∈ S ∧ chosenChild S q ∣ 1+q ∧
        chosenChild S q < q ∧ 2*(chosenChild S q-1) ≤ q-1) := by
  classical
  by_cases h : ∃ p ∈ S, p ∣ 1+q
  · right
    have hs := Classical.choose_spec h
    have hGrow := shift_growth (hP q hq).1 (hP q hq).2
      (hP _ hs.1).1 (hP _ hs.1).2 hs.2
    simpa only [chosenChild,dif_pos h] using ⟨hs.1,hs.2,hGrow.1,hGrow.2⟩
  · exact Or.inl ⟨fun p hp hd => h ⟨p,hp,hd⟩, by simp [chosenChild,h]⟩

#print axioms unique_shift_parent
#print axioms leaf_odd_part_dvd


private def shiftTrace (child : ℕ → ℕ) (q : ℕ) : ℕ × ℕ :=
  if h : child q < q then
    let next := shiftTrace child (child q)
    (next.1, next.2+1)
  else (q,0)
termination_by q

private theorem shiftTrace_terminal (child : ℕ → ℕ) {q : ℕ} (h : ¬child q < q) :
    shiftTrace child q = (q,0) := by
  rw [shiftTrace, dif_neg h]

private theorem shiftTrace_step (child : ℕ → ℕ) {q : ℕ} (h : child q < q) :
    shiftTrace child q = ((shiftTrace child (child q)).1, (shiftTrace child (child q)).2+1) := by
  rw [shiftTrace, dif_pos h]

private theorem chosen_trace_spec (S : Finset ℕ)
    (hP : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) :
    ∀ q ∈ S, let z := shiftTrace (chosenChild S) q
      z.1 ∈ S ∧ ShiftLeaf S z.1 ∧ 2^z.2*(z.1-1) ≤ q-1 := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq
    let f := chosenChild S
    change (shiftTrace f q).1 ∈ S ∧ ShiftLeaf S (shiftTrace f q).1 ∧
      2^(shiftTrace f q).2*((shiftTrace f q).1-1) ≤ q-1
    rcases chosenChild_cases hP hq with ⟨hLeaf,hSelf⟩ | ⟨hc,_,hlt,hGrowth⟩
    · have hNot : ¬f q < q := by simp [f,hSelf]
      rw [shiftTrace_terminal f hNot]
      exact ⟨hq,hLeaf,by simp⟩
    · have h' := ih (f q) hlt hc
      change (shiftTrace f (f q)).1 ∈ S ∧ ShiftLeaf S (shiftTrace f (f q)).1 ∧
        2^(shiftTrace f (f q)).2*((shiftTrace f (f q)).1-1) ≤ f q-1 at h'
      rw [shiftTrace_step f hlt]
      refine ⟨h'.1,h'.2.1,?_⟩
      change 2^((shiftTrace f (f q)).2+1)*((shiftTrace f (f q)).1-1) ≤ q-1
      calc
        _ = 2*(2^(shiftTrace f (f q)).2*((shiftTrace f (f q)).1-1)) := by
          rw [pow_succ]
          ring
        _ ≤ 2*(f q-1) := Nat.mul_le_mul_left _ h'.2.2
        _ ≤ _ := hGrowth

private theorem chosen_trace_injective {A c : ℕ} {S : Finset ℕ}
    (hP : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ¬p ∣ c)
    (hBalance : (∏ t ∈ S,(1+t)) ∣ (2^A*c)*(∏ t ∈ S,t)) :
    Set.InjOn (shiftTrace (chosenChild S)) (S : Set ℕ) := by
  let f := chosenChild S
  have hPS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 3 ≤ p :=
    ⟨(hP p hp).1,(hP p hp).2.1⟩
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq r hr he
    change q ∈ S at hq
    change r ∈ S at hr
    change shiftTrace f q = shiftTrace f r at he
    rcases chosenChild_cases hPS hq with ⟨_,hQ⟩ | ⟨hqC,hqD,hqI,_⟩
    · have hqT : ¬f q < q := by simp [f,hQ]
      rw [shiftTrace_terminal f hqT] at he
      rcases chosenChild_cases hPS hr with ⟨_,hR⟩ | ⟨_,_,hrI,_⟩
      · have hrT : ¬f r < r := by simp [f,hR]
        rw [shiftTrace_terminal f hrT] at he
        exact congrArg Prod.fst he
      · rw [shiftTrace_step f hrI] at he
        have hm := congrArg Prod.snd he
        omega
    · rw [shiftTrace_step f hqI] at he
      rcases chosenChild_cases hPS hr with ⟨_,hR⟩ | ⟨hrC,hrD,hrI,_⟩
      · have hrT : ¬f r < r := by simp [f,hR]
        rw [shiftTrace_terminal f hrT] at he
        have hm := congrArg Prod.snd he
        omega
      · rw [shiftTrace_step f hrI] at he
        have hNext : shiftTrace f (f q) = shiftTrace f (f r) := by
          refine Prod.ext ?_ ?_
          · have hLeaf := congrArg (fun z : ℕ × ℕ => z.1) he
            change (shiftTrace f (f q)).1 = (shiftTrace f (f r)).1 at hLeaf
            exact hLeaf
          · have hDepth := congrArg Prod.snd he
            change (shiftTrace f (f q)).2+1 = (shiftTrace f (f r)).2+1 at hDepth
            omega
        have hSeen : f q = f r := ih (f q) hqI hqC hrC hNext
        have hRight : f q ∣ 1+r := by rwa [hSeen]
        exact unique_shift_parent hP hBalance hqC hq hr hqD hRight

#print axioms chosen_trace_spec
#print axioms chosen_trace_injective


/-- A finite simple-prime support is uniformly sparse by size. The bound
depends only on the divisor count of the fixed odd core. -/
theorem prime_support_count {A c : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hP : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ¬p ∣ c)
    (hBalance : (∏ t ∈ S,(1+t)) ∣ (2^A*c)*(∏ t ∈ S,t)) (X : ℕ) :
    (S.filter fun p => p ≤ X).card ≤ c.divisors.card*(Nat.log 2 (X+1)+1)^2 := by
  classical
  let f := chosenChild S
  let L := Nat.log 2 (X+1)+1
  let G := c.divisors ×ˢ (range L ×ˢ range L)
  let key (q : ℕ) : ℕ × (ℕ × ℕ) :=
    let t := shiftTrace f q
    (ordCompl[2] (1+t.1),((1+t.1).factorization 2,t.2))
  have hPS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 3 ≤ p := ⟨(hP p hp).1,(hP p hp).2.1⟩
  have hMaps (q : ℕ) (hq : q ∈ S.filter fun p => p ≤ X) : key q ∈ G := by
    obtain ⟨hqS,hqX⟩ := mem_filter.mp hq
    let t := shiftTrace f q
    have ht := chosen_trace_spec S hPS q hqS
    change t.1 ∈ S ∧ ShiftLeaf S t.1 ∧ 2^t.2*(t.1-1) ≤ q-1 at ht
    have hMin := (hPS t.1 ht.1).2
    have hBelow : t.1 ≤ q := by
      have hPos : 1 ≤ (2 : ℕ)^t.2 := pow_pos (by decide : 0 < (2 : ℕ)) _
      have hLeaf := (Nat.mul_le_mul_right (t.1-1) hPos).trans ht.2.2
      omega
    have hpL := Nat.ordProj_le (n := 1+t.1) 2 (by omega)
    change 2^((1+t.1).factorization 2) ≤ 1+t.1 at hpL
    have hDepth : (2 : ℕ)^t.2 ≤ X+1 := calc
      _ ≤ 2^t.2*(t.1-1) := by
        simpa only [mul_one] using Nat.mul_le_mul_left (2^t.2) (by omega : 1 ≤ t.1-1)
      _ ≤ q-1 := ht.2.2
      _ ≤ _ := by omega
    have hd := leaf_odd_part_dvd (fun p hp => (hP p hp).1) hBalance ht.1 ht.2.1
    have hLog (k : ℕ) : k ≤ Nat.log 2 (X+1) ↔ 2^k ≤ X+1 :=
      Nat.le_log_iff_pow_le (by decide : 1 < (2 : ℕ)) (by omega : X+1 ≠ 0)
    refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hc⟩,mem_product.mpr ⟨?_,?_⟩⟩
    · apply mem_range.mpr
      have hK := (hLog _).mpr (hpL.trans (by omega))
      change (1+t.1).factorization 2 < Nat.log 2 (X+1)+1
      omega
    · apply mem_range.mpr
      have hH := (hLog _).mpr hDepth
      change t.2 < Nat.log 2 (X+1)+1
      omega
  have hInj : Set.InjOn key ((S.filter fun p => p ≤ X) : Set ℕ) := by
    intro q hq r hr hEq
    let t := shiftTrace f q
    let u := shiftTrace f r
    have hD := congrArg Prod.fst hEq
    have hK := congrArg (fun z : ℕ × (ℕ × ℕ) => z.2.1) hEq
    have hH := congrArg (fun z : ℕ × (ℕ × ℕ) => z.2.2) hEq
    change ordCompl[2] (1+t.1) = ordCompl[2] (1+u.1) at hD
    change (1+t.1).factorization 2 = (1+u.1).factorization 2 at hK
    change t.2 = u.2 at hH
    have ht := Nat.ordProj_mul_ordCompl_eq_self (1+t.1) 2
    have hu := Nat.ordProj_mul_ordCompl_eq_self (1+u.1) 2
    rw [hD,hK,hu] at ht
    have hLeaf : t.1 = u.1 := by omega
    exact chosen_trace_injective hP hBalance (mem_filter.mp hq).1 (mem_filter.mp hr).1
      (Prod.ext hLeaf hH)
  have hCard := card_le_card_of_injOn key hMaps hInj
  simpa only [G,card_product,card_range,L,pow_two] using hCard

/-- The exact balance condition in the seed-fork step gives the same bound. -/
theorem prime_support_count_of_unitary_balance {a c U : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hP : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ¬p ∣ 2^a*c)
    (hBalance : U*(∏ t ∈ S,(1+t)) = (2*(2^a*c))*(∏ t ∈ S,t)) (X : ℕ) :
    (S.filter fun p => p ≤ X).card ≤ c.divisors.card*(Nat.log 2 (X+1)+1)^2 := by
  have hCore (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 3 ≤ p ∧ ¬p ∣ c := by
    obtain ⟨hprime,h3,hn⟩ := hP p hp
    exact ⟨hprime,h3,fun hd => hn (hd.mul_left _)⟩
  have hRight : (2*(2^a*c)) = 2^(a+1)*c := by rw [pow_succ]; ring
  apply prime_support_count (A := a+1) hc hCore ?_ X
  rw [← hRight, ← hBalance]
  exact dvd_mul_left _ _

#print axioms prime_support_count
#print axioms prime_support_count_of_unitary_balance


private def bandWeight (j : ℕ) : ℚ := ((j : ℚ)+2)^2 / (2:ℚ)^j

private def tailMajorant (j : ℕ) : ℚ := (2*((j : ℚ)+3)^2+4) / (2:ℚ)^j

private theorem tailMajorant_succ (j : ℕ) :
    bandWeight j + tailMajorant (j+1) = tailMajorant j := by
  simp only [bandWeight,tailMajorant,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp
  ring

private theorem sum_bandWeight_add_tail (M K : ℕ) :
    (∑ i ∈ range K, bandWeight (M+i)) + tailMajorant (M+K) = tailMajorant M := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [sum_range_succ, add_assoc, ← Nat.add_assoc, tailMajorant_succ, ih]

/-- The contribution of simple primes at least `2^M` has a uniform reciprocal tail
for a fixed core `c`. The rational bound is independent of `A` and `S`. -/
theorem prime_support_reciprocal_tail {A c : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hP : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ¬p ∣ c)
    (hBalance : (∏ p ∈ S,(1+p)) ∣ (2^A*c)*(∏ p ∈ S,p)) (M : ℕ) :
    (∑ p ∈ S.filter (fun p => 2^M ≤ p), (1:ℚ)/(p:ℚ)) ≤
      (c.divisors.card : ℚ) * ((2*((M : ℚ)+3)^2+4) / (2:ℚ)^M) := by
  let big := S.filter (fun p => 2^M ≤ p)
  let band (p : ℕ) := Nat.log 2 p-M
  let K := (big.image band).sup id+1
  have hMaps (p : ℕ) (hp : p ∈ big) : band p ∈ range K :=
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) (mem_image_of_mem band hp)))
  have hTwo : 1 < (2 : ℕ) := by decide
  have hBand (i : ℕ) (p : ℕ) (hp : p ∈ big.filter (fun q => band q = i)) :
      p ∈ S ∧ 2^(M+i) ≤ p ∧ p < 2^(M+i+1) := by
    obtain ⟨hpBig,hi⟩ := mem_filter.mp hp
    obtain ⟨hpS,hpM⟩ := mem_filter.mp hpBig
    have hpPos := (hP p hpS).1.ne_zero
    have hM := (Nat.le_log_iff_pow_le hTwo hpPos).mpr hpM
    have hLog : M+i = Nat.log 2 p := by
      change Nat.log 2 p-M = i at hi
      omega
    rw [hLog]
    exact ⟨hpS,Nat.pow_log_le_self 2 hpPos,Nat.lt_pow_succ_log_self hTwo p⟩
  have hBound (i : ℕ) :
      (∑ p ∈ big.filter (fun q => band q = i), (1:ℚ)/(p:ℚ)) ≤
        (c.divisors.card : ℚ) * bandWeight (M+i) := by
    let bucket := big.filter (fun q => band q = i)
    let j := M+i
    have hSubset : bucket ⊆ S.filter (fun p => p ≤ 2^(j+1)-1) := by
      intro p hp
      have h := hBand i p hp
      exact mem_filter.mpr ⟨h.1,Nat.le_sub_one_of_lt h.2.2⟩
    have hCount := (card_le_card hSubset).trans
      (prime_support_count hc hP hBalance (2^(j+1)-1))
    have hPower : (2:ℕ)^(j+1)-1+1 = 2^(j+1) := by
      have hPos : 0 < (2:ℕ)^(j+1) := by positivity
      omega
    rw [hPower,Nat.log_pow hTwo] at hCount
    change (∑ p ∈ bucket, (1:ℚ)/(p:ℚ)) ≤ (c.divisors.card : ℚ) * bandWeight j
    calc
      _ ≤ ∑ _p ∈ bucket, (1:ℚ)/(2:ℚ)^j := by
        apply sum_le_sum
        intro p hp
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast (hBand i p hp).2.1
      _ = (bucket.card : ℚ) / (2:ℚ)^j := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
      _ ≤ _ := by
        rw [bandWeight, ← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast hCount
  have hFinite : (∑ i ∈ range K, bandWeight (M+i)) ≤ tailMajorant M := by
    rw [← sum_bandWeight_add_tail M K]
    exact le_add_of_nonneg_right (by unfold tailMajorant; positivity)
  change (∑ p ∈ big, (1:ℚ)/(p:ℚ)) ≤ (c.divisors.card : ℚ) * tailMajorant M
  calc
    _ = ∑ i ∈ range K, ∑ p ∈ big.filter (fun q => band q = i), (1:ℚ)/(p:ℚ) :=
      (sum_fiberwise_of_maps_to hMaps _).symm
    _ ≤ ∑ i ∈ range K, (c.divisors.card : ℚ) * bandWeight (M+i) :=
      sum_le_sum (fun i _ => hBound i)
    _ = (c.divisors.card : ℚ) * (∑ i ∈ range K, bandWeight (M+i)) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hFinite (by positivity)

#print axioms prime_support_reciprocal_tail

private theorem one_sub_sum_mul_prod_le_one (T : Finset ℕ) (f : ℕ → ℚ)
    (hf : ∀ p, 0 ≤ f p) :
    (1 - ∑ p ∈ T, f p) * (∏ p ∈ T, (1 + f p)) ≤ 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
      have hSum : 0 ≤ ∑ q ∈ T, f q := sum_nonneg (fun q _ => hf q)
      have hProd : 0 ≤ ∏ q ∈ T, (1 + f q) :=
        prod_nonneg (fun q _ => add_nonneg zero_le_one (hf q))
      have hStep : (1 - (f p + ∑ q ∈ T, f q)) * (1 + f p) ≤ 1 - ∑ q ∈ T, f q := by
        nlinarith [mul_nonneg (hf p) hSum, sq_nonneg (f p)]
      rw [sum_insert hp, prod_insert hp, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hStep hProd).trans ih

/-- A rational upper bound on the product of abundance factors from primes at least
`2^M`. Its denominator is positive once the reciprocal tail bound is below 1. -/
theorem prime_support_product_tail {A c : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hP : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ¬p ∣ c)
    (hBalance : (∏ p ∈ S, (1 + p)) ∣ (2^A * c) * (∏ p ∈ S, p)) (M : ℕ) :
    let error := (c.divisors.card : ℚ) * ((2 * ((M : ℚ) + 3)^2 + 4) / (2 : ℚ)^M)
    error < 1 →
      (∏ p ∈ S.filter (fun p => 2^M ≤ p), (1 + (1 : ℚ) / (p : ℚ))) ≤
        1 / (1 - error) := by
  dsimp only
  intro hError
  let T := S.filter (fun p => 2^M ≤ p)
  let f (p : ℕ) : ℚ := 1 / (p : ℚ)
  have hNonneg (p : ℕ) : 0 ≤ f p := by unfold f; positivity
  have hProd : 0 ≤ ∏ p ∈ T, (1 + f p) :=
    prod_nonneg (fun p _ => add_nonneg zero_le_one (hNonneg p))
  have hTail := prime_support_reciprocal_tail hc hP hBalance M
  apply (le_div_iff₀ (sub_pos.mpr hError)).2
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hTail 1) hProd).trans
    (one_sub_sum_mul_prod_le_one T f hNonneg)

#print axioms prime_support_product_tail

end Erdos1052ShiftSupport
