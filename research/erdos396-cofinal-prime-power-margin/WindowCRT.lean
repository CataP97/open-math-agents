import Mathlib

/-! A parameterized CRT family in which each normalized row is a fixed power minus one. -/

namespace Erdos396CyclotomicPowers

open Finset

theorem simultaneous_power_window {w L : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime)
    (hcover : ∀ i : Fin w, (i.val+1).primeFactors ⊆ P)
    (e : Fin w → ℕ) (he : ∀ i, 0 < e i)
    (hcop : Pairwise (Function.onFun Nat.Coprime e)) :
    ∃ A E : ℕ, 0 < A ∧ 0 < E ∧
      (∀ i, e i ∣ E) ∧ (∀ p∈P, p^L∣A) ∧
      ∃ base : Fin w → ℕ, (∀ i, 0 < base i) ∧
        ∀ (t : ℕ) (i : Fin w), A*t^E = (i.val+1)*(base i*t^(E/e i))^e i := by
  classical
  let E : ℕ := ∏ i, e i
  have hE : 0 < E := prod_pos (fun i _ => he i)
  have heD (i : Fin w) : e i ∣ E := dvd_prod_of_mem e (mem_univ i)
  let crt (p : ℕ) :=
    Nat.chineseRemainderOfFinset (fun i : Fin w => (i.val+1).factorization p) e univ
      (fun i _ => (he i).ne') (by intro i _ j _ hij; exact hcop hij)
  let excess (p : ℕ) : ℕ := L + ∑ i : Fin w, (i.val+1).factorization p
  let b (p : ℕ) : ℕ := (crt p).val + E * excess p
  have excess_le (p : ℕ) : excess p ≤ b p := by
    calc
      _ = 1 * excess p := (one_mul _).symm
      _ ≤ E * excess p := Nat.mul_le_mul_right _ hE
      _ ≤ _ := Nat.le_add_left _ _
  have hbL (p : ℕ) : L ≤ b p := (Nat.le_add_right _ _).trans (excess_le p)
  have hsmall (i : Fin w) (p : ℕ) : (i.val+1).factorization p ≤ b p := by
    have hi : (i.val+1).factorization p ≤ ∑ j : Fin w, (j.val+1).factorization p :=
      single_le_sum (f := fun j : Fin w => (j.val+1).factorization p)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact hi.trans ((Nat.le_add_left _ _).trans (excess_le p))
  have hmod (i : Fin w) (p : ℕ) : b p ≡ (i.val+1).factorization p [MOD e i] := by
    have hz : E * excess p ≡ 0 [MOD e i] :=
      Nat.modEq_zero_iff_dvd.mpr ((heD i).trans (dvd_mul_right E _))
    simpa only [b, add_zero] using ((crt p).property i (mem_univ i)).add hz
  let A : ℕ := ∏ p∈P, p^b p
  let base (i : Fin w) : ℕ :=
    ∏ p∈P, p^((b p-(i.val+1).factorization p)/e i)
  have hA : 0 < A := prod_pos (fun p hp => pow_pos (hP p hp).pos _)
  have hL (p : ℕ) (hp : p∈P) : p^L∣A :=
    (pow_dvd_pow p (hbL p)).trans (dvd_prod_of_mem (fun q => q^b q) hp)
  have hb (i : Fin w) : 0 < base i := prod_pos (fun p hp => pow_pos (hP p hp).pos _)
  have factored (i : Fin w) : ∏ p∈P, p^((i.val+1).factorization p) = i.val+1 := by
    calc
      _ = ∏ p∈(i.val+1).primeFactors, p^((i.val+1).factorization p) := by
        symm
        apply prod_subset (hcover i)
        intro p _ hp
        have hz : (i.val+1).factorization p = 0 := by
          rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
        rw [hz, pow_zero]
      _ = i.val+1 :=
        (Nat.prod_primeFactors_pow_factorization (n:=i.val+1) (Nat.succ_ne_zero _)).symm
  have hexp (i : Fin w) (p : ℕ) :
      (i.val+1).factorization p + ((b p-(i.val+1).factorization p)/e i)*e i = b p := by
    rw [Nat.div_mul_cancel ((Nat.modEq_iff_dvd' (hsmall i p)).mp (hmod i p).symm)]
    exact Nat.add_sub_of_le (hsmall i p)
  have row (i : Fin w) : A = (i.val+1)*(base i)^e i := by
    symm
    rw [← factored i]
    dsimp only [A, base]
    rw [← prod_pow, ← prod_mul_distrib]
    apply prod_congr rfl
    intro p _
    rw [← pow_mul, ← pow_add, hexp]
  refine ⟨A, E, hA, hE, heD, hL, base, hb, ?_⟩
  intro t i
  rw [row i, mul_pow, ← pow_mul, Nat.div_mul_cancel (heD i), mul_assoc]

#print axioms simultaneous_power_window

end Erdos396CyclotomicPowers
