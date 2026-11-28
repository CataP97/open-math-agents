import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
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
private theorem prime_support_count_with_small_divisors {A c : ℕ} {S : Finset ℕ}
    (hP : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ¬p ∣ c)
    (hBalance : (∏ t ∈ S,(1+t)) ∣ (2^A*c)*(∏ t ∈ S,t)) (X : ℕ) (D : Finset ℕ)
    (hCover : ∀ d, d ∣ c → d ≤ X+1 → d ∈ D) :
    (S.filter fun p => p ≤ X).card ≤ D.card*(Nat.log 2 (X+1)+1)^2 := by
  classical
  let f := chosenChild S
  let L := Nat.log 2 (X+1)+1
  let G := D ×ˢ (range L ×ˢ range L)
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
    have hdX : ordCompl[2] (1+t.1) ≤ X+1 :=
      (Nat.le_of_dvd (by omega) (Nat.ordCompl_dvd (1+t.1) 2)).trans (by omega)
    refine mem_product.mpr ⟨hCover _ hd hdX,mem_product.mpr ⟨?_,?_⟩⟩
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

/-- Uniform support bound in terms of the number of divisors of a fixed core. -/
theorem prime_support_count {A c : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hP : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ¬p ∣ c)
    (hBalance : (∏ t ∈ S,(1+t)) ∣ (2^A*c)*(∏ t ∈ S,t)) (X : ℕ) :
    (S.filter fun p => p ≤ X).card ≤ c.divisors.card*(Nat.log 2 (X+1)+1)^2 :=
  prime_support_count_with_small_divisors hP hBalance X c.divisors
    (fun _ hd _ => Nat.mem_divisors.mpr ⟨hd,hc⟩)

/-- The number of core divisors up to X depends on the number of distinct
prime factors of the core, with no bound on their exponents. -/
theorem small_divisors_count_by_rank {c X : ℕ} (hc : c ≠ 0) (hX : X ≠ 0) :
    (c.divisors.filter (fun d => d ≤ X)).card ≤
      (Nat.log 2 X+1)^c.primeFactors.card := by
  classical
  let D := c.divisors.filter (fun d => d ≤ X)
  let L := Nat.log 2 X+1
  have hD (d : D) : d.val ∣ c ∧ d.val ≤ X := by
    obtain ⟨hd,hSize⟩ := mem_filter.mp d.prop
    exact ⟨Nat.dvd_of_mem_divisors hd,hSize⟩
  have hNz (d : D) : d.val ≠ 0 := by
    intro h0
    have hm := (hD d).1
    rw [h0,Nat.zero_dvd] at hm
    exact hc hm
  have hExp (d : D) (p : c.primeFactors) : d.val.factorization p.val < L := by
    have hp := Nat.prime_of_mem_primeFactors p.prop
    have hPow : (2 : ℕ)^d.val.factorization p.val ≤ X :=
      (Nat.pow_le_pow_left hp.two_le _).trans
        ((Nat.ordProj_le p.val (hNz d)).trans (hD d).2)
    exact Nat.lt_succ_of_le ((Nat.le_log_iff_pow_le (by decide) hX).mpr hPow)
  let code (d : D) (p : c.primeFactors) : Fin L :=
    ⟨d.val.factorization p.val,hExp d p⟩
  have hInj : Function.Injective code := by
    intro d₁ d₂ h
    apply Subtype.ext
    apply Nat.eq_of_factorization_eq (hNz d₁) (hNz d₂)
    intro p
    by_cases hp : p ∈ c.primeFactors
    · exact congrArg Fin.val (congrFun h ⟨p,hp⟩)
    · have hZero (d : D) : d.val.factorization p = 0 := by
        apply Finsupp.notMem_support_iff.mp
        rw [Nat.support_factorization]
        exact fun hMem => hp (Nat.primeFactors_mono (hD d).1 hc hMem)
      rw [hZero d₁,hZero d₂]
  have hCard := Fintype.card_le_of_injective code hInj
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,D,L] using hCard

/-- The small simple-prime support grows at most polylogarithmically,
uniformly in the core prime powers and the exponent of 2. -/
theorem prime_support_count_by_rank {A c : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hP : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ¬p ∣ c)
    (hBalance : (∏ t ∈ S,(1+t)) ∣ (2^A*c)*(∏ t ∈ S,t)) (X : ℕ) :
    (S.filter fun p => p ≤ X).card ≤
      (Nat.log 2 (X+1)+1)^(c.primeFactors.card+2) := by
  let D := c.divisors.filter (fun d => d ≤ X+1)
  calc
    _ ≤ D.card * (Nat.log 2 (X+1)+1)^2 :=
      prime_support_count_with_small_divisors hP hBalance X D (fun _ hd hBound =>
        mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hc⟩,hBound⟩)
    _ ≤ (Nat.log 2 (X+1)+1)^c.primeFactors.card * (Nat.log 2 (X+1)+1)^2 :=
      Nat.mul_le_mul_right _ (small_divisors_count_by_rank hc (Nat.succ_ne_zero X))
    _ = _ := (pow_add _ _ _).symm

#print axioms small_divisors_count_by_rank
#print axioms prime_support_count_by_rank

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


private theorem dyadic_log (j : ℕ) :
    Nat.log 2 ((2:ℕ)^(j+1)-1+1)+1 = j+2 := by
  have hp : 1 ≤ (2:ℕ)^(j+1) := Nat.succ_le_of_lt (pow_pos (by decide) _)
  rw [Nat.sub_add_cancel hp,Nat.log_pow (by decide : 1 < (2:ℕ))]

private theorem reciprocal_tail_from_dyadic_counts {S : Finset ℕ}
    (hPositive : ∀ p ∈ S, p ≠ 0) (M : ℕ) (cap : ℕ → ℕ) (B : ℚ)
    (hCount : ∀ j, (S.filter (fun p => p ≤ 2^(j+1)-1)).card ≤ cap j)
    (hSum : ∀ K, (∑ i ∈ range K, (cap (M+i) : ℚ)/(2:ℚ)^(M+i)) ≤ B) :
    (∑ p ∈ S.filter (fun p => 2^M ≤ p), (1:ℚ)/(p:ℚ)) ≤ B := by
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
    have hpPos := hPositive p hpS
    have hM := (Nat.le_log_iff_pow_le hTwo hpPos).mpr hpM
    have hLog : M+i = Nat.log 2 p := by
      change Nat.log 2 p-M = i at hi
      omega
    rw [hLog]
    exact ⟨hpS,Nat.pow_log_le_self 2 hpPos,Nat.lt_pow_succ_log_self hTwo p⟩
  have hBound (i : ℕ) :
      (∑ p ∈ big.filter (fun q => band q = i), (1:ℚ)/(p:ℚ)) ≤
        (cap (M+i) : ℚ)/(2:ℚ)^(M+i) := by
    let bucket := big.filter (fun q => band q = i)
    let j := M+i
    have hSubset : bucket ⊆ S.filter (fun p => p ≤ 2^(j+1)-1) := by
      intro p hp
      have h := hBand i p hp
      exact mem_filter.mpr ⟨h.1,Nat.le_sub_one_of_lt h.2.2⟩
    have hCard := (card_le_card hSubset).trans (hCount j)
    calc
      _ ≤ ∑ _p ∈ bucket, (1:ℚ)/(2:ℚ)^j := by
        apply sum_le_sum
        intro p hp
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast (hBand i p hp).2.1
      _ = (bucket.card : ℚ)/(2:ℚ)^j := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast hCard
  change (∑ p ∈ big, (1:ℚ)/(p:ℚ)) ≤ B
  calc
    _ = ∑ i ∈ range K, ∑ p ∈ big.filter (fun q => band q = i), (1:ℚ)/(p:ℚ) :=
      (sum_fiberwise_of_maps_to hMaps _).symm
    _ ≤ ∑ i ∈ range K, (cap (M+i) : ℚ)/(2:ℚ)^(M+i) :=
      sum_le_sum (fun i _ => hBound i)
    _ ≤ _ := hSum K

private theorem sum_weight_add_tail (M K : ℕ) (weight tail : ℕ → ℚ)
    (hStep : ∀ j, weight j + tail (j+1) = tail j) :
    (∑ i ∈ range K, weight (M+i)) + tail (M+K) = tail M := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [sum_range_succ,add_assoc,← Nat.add_assoc,hStep,ih]

private theorem sum_weight_le_tail (M K : ℕ) (weight tail : ℕ → ℚ)
    (hStep : ∀ j, weight j + tail (j+1) = tail j) (hPos : ∀ j, 0 ≤ tail j) :
    (∑ i ∈ range K, weight (M+i)) ≤ tail M := by
  rw [← sum_weight_add_tail M K weight tail hStep]
  exact le_add_of_nonneg_right (hPos _)

private def dyadicWeight (k j : ℕ) : ℚ := ((j : ℚ)+2)^k / (2:ℚ)^j

private def quadraticTail (j : ℕ) : ℚ := (2*((j : ℚ)+3)^2+4) / (2:ℚ)^j

private def cubicTail (j : ℕ) : ℚ :=
  (2*(j : ℚ)^3+18*(j : ℚ)^2+66*(j : ℚ)+102) / (2:ℚ)^j

private theorem quadraticTail_succ (j : ℕ) :
    dyadicWeight 2 j + quadraticTail (j+1) = quadraticTail j := by
  simp only [dyadicWeight,quadraticTail,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp
  ring

private theorem cubicTail_succ (j : ℕ) :
    dyadicWeight 3 j + cubicTail (j+1) = cubicTail j := by
  simp only [dyadicWeight,cubicTail,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp
  ring

/-- The contribution of primes at least 2^M has a reciprocal tail for a
fixed core c, independent of A and S. -/
theorem prime_support_reciprocal_tail {A c : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hP : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ¬p ∣ c)
    (hBalance : (∏ p ∈ S,(1+p)) ∣ (2^A*c)*(∏ p ∈ S,p)) (M : ℕ) :
    (∑ p ∈ S.filter (fun p => 2^M ≤ p), (1:ℚ)/(p:ℚ)) ≤
      (c.divisors.card : ℚ) * ((2*((M : ℚ)+3)^2+4) / (2:ℚ)^M) := by
  change _ ≤ (c.divisors.card : ℚ) * quadraticTail M
  apply reciprocal_tail_from_dyadic_counts (fun p hp => (hP p hp).1.ne_zero) M
    (fun j => c.divisors.card*(j+2)^2)
  · intro j
    simpa only [dyadic_log] using prime_support_count hc hP hBalance (2^(j+1)-1)
  · intro K
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,mul_div_assoc,← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [dyadicWeight,Nat.cast_add] using
      sum_weight_le_tail M K (dyadicWeight 2) quadraticTail quadraticTail_succ
        (fun j => by unfold quadraticTail; positivity)

/-- With at most one distinct prime in the core, the reciprocal tail is
uniform in that prime, its exponent, and the exponent of 2. -/
theorem prime_support_reciprocal_tail_rank_one {A c : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hRank : c.primeFactors.card ≤ 1)
    (hP : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ¬p ∣ c)
    (hBalance : (∏ p ∈ S,(1+p)) ∣ (2^A*c)*(∏ p ∈ S,p)) (M : ℕ) :
    (∑ p ∈ S.filter (fun p => 2^M ≤ p), (1:ℚ)/(p:ℚ)) ≤
      (2*(M : ℚ)^3+18*(M : ℚ)^2+66*(M : ℚ)+102) / (2:ℚ)^M := by
  change _ ≤ cubicTail M
  apply reciprocal_tail_from_dyadic_counts (fun p hp => (hP p hp).1.ne_zero) M (fun j => (j+2)^3)
  · intro j
    have hCard := prime_support_count_by_rank hc hP hBalance (2^(j+1)-1)
    rw [dyadic_log] at hCard
    exact hCard.trans (Nat.pow_le_pow_right (by omega) (by omega))
  · intro K
    simpa only [dyadicWeight,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat] using
      sum_weight_le_tail M K (dyadicWeight 3) cubicTail cubicTail_succ
        (fun j => by unfold cubicTail; positivity)

#print axioms prime_support_reciprocal_tail
#print axioms prime_support_reciprocal_tail_rank_one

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

private theorem product_bound_from_reciprocal_sum (T : Finset ℕ) {error : ℚ}
    (hError : error < 1) (hTail : (∑ p ∈ T, (1:ℚ)/(p:ℚ)) ≤ error) :
    (∏ p ∈ T, (1 + (1:ℚ)/(p:ℚ))) ≤ 1/(1-error) := by
  let f (p : ℕ) : ℚ := 1 / (p : ℚ)
  have hNonneg (p : ℕ) : 0 ≤ f p := by unfold f; positivity
  have hProd : 0 ≤ ∏ p ∈ T, (1 + f p) :=
    prod_nonneg (fun p _ => add_nonneg zero_le_one (hNonneg p))
  apply (le_div_iff₀ (sub_pos.mpr hError)).2
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hTail 1) hProd).trans
    (one_sub_sum_mul_prod_le_one T f hNonneg)

/-- A rational upper bound for the abundance factors from primes at
least 2^M, with c fixed. -/
theorem prime_support_product_tail {A c : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hP : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ¬p ∣ c)
    (hBalance : (∏ p ∈ S, (1 + p)) ∣ (2^A * c) * (∏ p ∈ S, p)) (M : ℕ) :
    let error := (c.divisors.card : ℚ) * ((2 * ((M : ℚ) + 3)^2 + 4) / (2 : ℚ)^M)
    error < 1 →
      (∏ p ∈ S.filter (fun p => 2^M ≤ p), (1 + (1 : ℚ) / (p : ℚ))) ≤ 1 / (1 - error) := by
  dsimp only
  intro hError
  exact product_bound_from_reciprocal_sum _ hError (prime_support_reciprocal_tail hc hP hBalance M)

/-- A uniform product tail for cores with at most one distinct prime. -/
theorem prime_support_product_tail_rank_one {A c : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hRank : c.primeFactors.card ≤ 1)
    (hP : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ¬p ∣ c)
    (hBalance : (∏ p ∈ S, (1 + p)) ∣ (2^A * c) * (∏ p ∈ S, p)) (M : ℕ) :
    let error := (2*(M : ℚ)^3+18*(M : ℚ)^2+66*(M : ℚ)+102) / (2:ℚ)^M
    error < 1 →
      (∏ p ∈ S.filter (fun p => 2^M ≤ p), (1 + (1 : ℚ) / (p : ℚ))) ≤ 1 / (1 - error) := by
  dsimp only
  intro hError
  exact product_bound_from_reciprocal_sum _ hError
    (prime_support_reciprocal_tail_rank_one hc hRank hP hBalance M)

/-- The known abundance factors and primes below 2^M must put their
partial product inside a uniform rational interval about 2. -/
theorem prime_support_prefix_interval_rank_one {A c : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hRank : c.primeFactors.card ≤ 1)
    (hP : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ¬p ∣ c)
    (hBalance : (∏ p ∈ S, (1 + p)) ∣ (2^A * c) * (∏ p ∈ S, p))
    (M : ℕ) (baseRatio : ℚ) (hBase : 0 ≤ baseRatio)
    (hEquation : baseRatio * (∏ p ∈ S, (1+(1:ℚ)/(p:ℚ))) = 2) :
    let error := (2*(M : ℚ)^3+18*(M : ℚ)^2+66*(M : ℚ)+102) / (2:ℚ)^M
    let partialProduct := baseRatio * (∏ p ∈ S.filter (fun p => p < 2^M), (1+(1:ℚ)/(p:ℚ)))
    error < 1 → 2*(1-error) ≤ partialProduct ∧ partialProduct ≤ 2 := by
  dsimp only
  intro hError
  let error := cubicTail M
  change error < 1 at hError
  let f (p : ℕ) : ℚ := 1+(1:ℚ)/(p:ℚ)
  let T := S.filter (fun p => p < 2^M)
  let U := S.filter (fun p => 2^M ≤ p)
  let R := baseRatio * ∏ p ∈ T, f p
  have hNonneg (p : ℕ) : 0 ≤ f p := by unfold f; positivity
  have hR : 0 ≤ R := mul_nonneg hBase (prod_nonneg fun p _ => hNonneg p)
  have hPartition : (∏ p ∈ T, f p) * (∏ p ∈ U, f p) = ∏ p ∈ S, f p := by
    simpa only [T,U,not_lt] using prod_filter_mul_prod_filter_not S (fun p => p < 2^M) f
  have hFull : R * (∏ p ∈ U, f p) = 2 := by
    change (baseRatio * (∏ p ∈ T, f p)) * (∏ p ∈ U, f p) = 2
    rw [mul_assoc,hPartition]
    exact hEquation
  have hOne : 1 ≤ ∏ p ∈ U, f p := one_le_prod (fun p _ => by
    unfold f
    exact le_add_of_nonneg_right (by positivity))
  have hTail : (∏ p ∈ U, f p) ≤ 1/(1-error) :=
    prime_support_product_tail_rank_one hc hRank hP hBalance M hError
  change 2*(1-error) ≤ R ∧ R ≤ 2
  constructor
  · have hUpper := mul_le_mul_of_nonneg_left hTail hR
    rw [hFull,← mul_div_assoc,mul_one] at hUpper
    exact (le_div_iff₀ (sub_pos.mpr hError)).mp hUpper
  · simpa only [mul_one,hFull] using mul_le_mul_of_nonneg_left hOne hR

/-- A positive finite-prefix gap, once established, bounds the power of 2. -/
theorem two_power_bound_of_prefix_gap (a : ℕ) (ratio error : ℚ)
    (hTest : 2*(1-error) ≤ (1+1/(2:ℚ)^a)*ratio)
    (hGap : ratio < 2*(1-error)) :
    (2:ℚ)^a ≤ ratio/(2*(1-error)-ratio) := by
  have hp : 0 < (2:ℚ)^a := by positivity
  have hPart : 2*(1-error)-ratio ≤ ratio/(2:ℚ)^a := calc
    _ ≤ (1+1/(2:ℚ)^a)*ratio-ratio := sub_le_sub_right hTest _
    _ = _ := by ring
  have hBound := (le_div_iff₀ hp).mp hPart
  apply (le_div_iff₀ (sub_pos.mpr hGap)).mpr
  rwa [mul_comm]

#print axioms prime_support_product_tail
#print axioms prime_support_product_tail_rank_one
#print axioms prime_support_prefix_interval_rank_one
#print axioms two_power_bound_of_prefix_gap

/-- Apply the finite-prefix test directly to the natural-number balance
for a single repeated odd prime z with exponent e. -/
theorem one_repeated_prime_prefix_test {a z e : ℕ} {S : Finset ℕ}
    (hz : z.Prime) (he : 0 < e)
    (hP : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ¬p ∣ z^e)
    (hBalance : (1+2^a)*(1+z^e)*(∏ p ∈ S, (1+p)) =
      (2*(2^a*z^e))*(∏ p ∈ S,p)) (M : ℕ) :
    let error := (2*(M : ℚ)^3+18*(M : ℚ)^2+66*(M : ℚ)+102) / (2:ℚ)^M
    let partialProduct := (1+1/(2:ℚ)^a)*(1+1/(z:ℚ)^e) *
      (∏ p ∈ S.filter (fun p => p < 2^M), (1+(1:ℚ)/(p:ℚ)))
    error < 1 → 2*(1-error) ≤ partialProduct ∧ partialProduct ≤ 2 := by
  let R : ℚ := (1+1/(2:ℚ)^a)*(1+1/(z:ℚ)^e)
  have hzQ : (z:ℚ) ≠ 0 := by exact_mod_cast hz.ne_zero
  have hc : z^e ≠ 0 := pow_ne_zero _ hz.ne_zero
  have hRank : (Nat.primeFactors (z^e)).card ≤ 1 := by
    simp [Nat.primeFactors_pow z he.ne',hz.primeFactors]
  have hDiv : (∏ p ∈ S, (1+p)) ∣ (2^(a+1)*z^e)*(∏ p ∈ S,p) := by
    rw [show 2^(a+1)*z^e = 2*(2^a*z^e) by rw [pow_succ]; ring, ← hBalance]
    exact dvd_mul_left _ _
  have hPos (p : ℕ) (hp : p ∈ S) : (p : ℚ) ≠ 0 := by
    exact_mod_cast (hP p hp).1.ne_zero
  have hProd : (∏ p ∈ S, (p:ℚ)) ≠ 0 := prod_ne_zero_iff.mpr hPos
  have hFactors :
      (∏ p ∈ S, (1+(1:ℚ)/(p:ℚ))) =
        (∏ p ∈ S, (1+(p:ℚ)))/(∏ p ∈ S,(p:ℚ)) := by
    rw [← prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    field_simp [hPos p hp]
    ring
  have hEq : R*(∏ p ∈ S, (1+(1:ℚ)/(p:ℚ))) = 2 := by
    have hRat := congrArg (fun x : ℕ => (x:ℚ)) hBalance
    push_cast at hRat
    rw [hFactors]
    unfold R
    field_simp [hProd,hzQ]
    convert hRat using 1 <;> ring
  exact prime_support_prefix_interval_rank_one hc hRank hP hDiv M R
    (by unfold R; positivity) hEq

#print axioms one_repeated_prime_prefix_test

end Erdos1052ShiftSupport
