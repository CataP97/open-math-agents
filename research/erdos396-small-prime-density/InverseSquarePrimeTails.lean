import GeometricPrimeTails
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Summing the inverse-square residue bounds above a fixed prime cutoff. -/

namespace Erdos396ModeratePrimeTails

open Finset

private theorem reciprocal_range (T m : ℕ) (hT : 0 < T) :
    (∑ i ∈ range m, (1:ℚ)/(((T:ℚ)+i+1)*((T:ℚ)+i))) =
      1/(T:ℚ)-1/((T:ℚ)+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih]
    push_cast
    have hTq : 0 < (T:ℚ) := by exact_mod_cast hT
    have hM : 0 < (T:ℚ)+m := by positivity
    have hS : 0 < (T:ℚ)+m+1 := by positivity
    field_simp [hTq.ne',hM.ne',hS.ne']
    ring

private theorem reciprocal_interval (T N : ℕ) (hT : 0 < T) :
    (∑ p ∈ Ioc T N, (1:ℚ)/((p:ℚ)*((p:ℚ)-1))) ≤ 1/(T:ℚ) := by
  by_cases hN : T ≤ N
  · let f : ℕ ↪ ℕ := ⟨fun i => T+1+i,fun x y h => by
      change T+1+x = T+1+y at h
      exact Nat.add_left_cancel h⟩
    have hIoc : Ioc T N = (range (N-T)).map f := by
      ext p
      rw [mem_Ioc,mem_map]
      constructor
      · intro hp
        refine ⟨p-T-1,mem_range.mpr (by omega),?_⟩
        change T+1+(p-T-1) = p
        omega
      · rintro ⟨i,hi,rfl⟩
        have hb := mem_range.mp hi
        change T < T+1+i ∧ T+1+i ≤ N
        omega
    have hEval (i : ℕ) :
        (1:ℚ)/(((f i:ℕ):ℚ)*(((f i:ℕ):ℚ)-1)) =
          (1:ℚ)/(((T:ℚ)+i+1)*((T:ℚ)+i)) := by
      change (1:ℚ)/(((T+1+i:ℕ):ℚ)*(((T+1+i:ℕ):ℚ)-1)) = _
      push_cast
      congr 1
      ring
    rw [hIoc,sum_map]
    simp_rw [hEval]
    rw [reciprocal_range T _ hT]
    exact sub_le_self _ (by positivity)
  · have hEmpty : Ioc T N = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hLo,hHi⟩ := mem_Ioc.mp hi
      omega
    rw [hEmpty,sum_empty]
    positivity

theorem inverse_square_prime_tail (F : ℕ → Finset ℕ) {N T d C : ℕ} (hT : 0 < T)
    (hSquare : ∀ p ∈ screenedPrimes N T d, (F p).card*p^2 ≤ C) :
    T*(screenedPrimeTail N T d F).card ≤ C := by
  let S := screenedPrimes N T d
  let f (p : ℕ) : ℚ := 1/((p:ℚ)*((p:ℚ)-1))
  have hSub : S ⊆ Ioc T N := by
    intro p hp
    obtain ⟨hpN,_,hpT,_⟩ := mem_filter.mp hp
    exact mem_Ioc.mpr ⟨hpT,Nat.le_of_lt_succ (mem_range.mp hpN)⟩
  have hEach (p) (hp : p ∈ S) : ((F p).card:ℚ) ≤ (C:ℚ)*f p := by
    have hp2 : 2 ≤ p := by have := (mem_Ioc.mp (hSub hp)).1; omega
    have hp1 : 1 ≤ p := by omega
    have hPq : 1 < (p:ℚ) := by exact_mod_cast (show 1 < p by omega)
    have hCalc : (F p).card*(p*(p-1)) ≤ C :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left p (Nat.sub_le p 1))).trans
        (by simpa only [pow_two] using hSquare p hp)
    have hQ : ((F p).card:ℚ)*((p:ℚ)*((p:ℚ)-1)) ≤ C := by
      rw [← Nat.cast_one,← Nat.cast_sub hp1]
      exact_mod_cast hCalc
    unfold f
    rw [mul_one_div]
    exact (le_div_iff₀ (by positivity)).mpr hQ
  have ht : ((screenedPrimeTail N T d F).card:ℚ) ≤ (C:ℚ)/T := calc
    _ ≤ ∑ p ∈ S, ((F p).card:ℚ) := by
      exact_mod_cast (card_biUnion_le (s := S) (t := F))
    _ ≤ ∑ p ∈ S, (C:ℚ)*f p := sum_le_sum hEach
    _ = (C:ℚ)*∑ p ∈ S, f p := (mul_sum _ _ _).symm
    _ ≤ (C:ℚ)*∑ p ∈ Ioc T N, f p := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum_of_subset_of_nonneg hSub
      intro p hp _
      have hpq : 1 ≤ (p:ℚ) := by
        exact_mod_cast (show 1 ≤ p from (Nat.succ_le_of_lt hT).trans (mem_Ioc.mp hp).1.le)
      unfold f
      positivity
    _ ≤ (C:ℚ)*(1/(T:ℚ)) := mul_le_mul_of_nonneg_left (reciprocal_interval T N hT) (by positivity)
    _ = _ := mul_one_div _ _
  have hCast : (T:ℚ)*((screenedPrimeTail N T d F).card:ℚ) ≤ C := by
    rw [mul_comm]
    exact (le_div_iff₀ (by exact_mod_cast hT)).mp ht
  exact_mod_cast hCast

#print axioms inverse_square_prime_tail

end Erdos396ModeratePrimeTails
