import ReciprocalTail

/-! A dimension-two prime-pair counting bound implies the required reciprocal summability. -/

namespace Erdos1052ReciprocalTail

open Finset

def pairShell (m j : ℕ) : Finset ℕ :=
  (Ico (2^j) (2^(j+1))).filter (fun r => r.Prime ∧ (m*r-1).Prime)

theorem summable_pair_weight_of_dyadic_cap {m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hCount : ∀ j : ℕ,
      ((pairShell m j).card : ℝ) ≤ C*((2^j : ℕ):ℝ)/((j:ℝ)+1)^2) :
    Summable (primePairWeight m) := by
  classical
  let H (j : ℕ) := C/((j:ℝ)+1)^2
  have hH : Summable H := by
    have h := Real.summable_one_div_nat_pow.mpr (show 1 < (2:ℕ) by decide)
    have hs : Summable (fun j : ℕ => 1/((j+1:ℕ):ℝ)^2) :=
      (summable_nat_add_iff (f:=fun j : ℕ => 1/(j:ℝ)^2) 1).mpr h
    simpa only [H, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, one_mul] using hs.mul_left C
  have nonneg (r : ℕ) : 0 ≤ primePairWeight m r := by
    unfold primePairWeight
    split <;> positivity
  have shell (j : ℕ) : (∑ r∈pairShell m j, (1:ℝ)/r) ≤ H j := by
    have hpow : (0:ℝ) < ((2^j : ℕ):ℝ) := by positivity
    calc
      _ ≤ ∑ _r∈pairShell m j, (1:ℝ)/((2^j:ℕ):ℝ) := by
        apply sum_le_sum
        intro r hr
        have hh : 2^j ≤ r := (mem_Ico.mp (mem_filter.mp hr).1).1
        exact one_div_le_one_div_of_le hpow (by exact_mod_cast hh)
      _ = ((pairShell m j).card:ℝ)*(1/((2^j:ℕ):ℝ)) := by simp
      _ ≤ (C*((2^j:ℕ):ℝ)/((j:ℝ)+1)^2)*(1/((2^j:ℕ):ℝ)) :=
        mul_le_mul_of_nonneg_right (hCount j) (by positivity)
      _ = H j := by
        dsimp [H]
        field_simp [hpow.ne']
  apply summable_of_sum_le nonneg (c:=∑' j, H j)
  intro S
  let log := Nat.log 2
  have group :
      (∑ j∈S.image log, ∑ r∈S.filter (fun r => log r=j), primePairWeight m r) =
        ∑ r∈S, primePairWeight m r :=
    sum_fiberwise_of_maps_to (fun r hr => mem_image_of_mem log hr) (primePairWeight m)
  rw [← group]
  apply le_trans _ (hH.sum_le_tsum (S.image log) (fun _ _ => div_nonneg hC (by positivity)))
  apply sum_le_sum
  intro j _
  let F := S.filter (fun r => log r=j)
  let G := F.filter (fun r => r.Prime ∧ (m*r-1).Prime)
  have hsub : G⊆pairShell m j := by
    intro r hr
    obtain ⟨hF,hP⟩ := mem_filter.mp hr
    have hlog := (mem_filter.mp hF).2
    have hl : 2^j ≤ r := by rw [← hlog]; exact Nat.pow_log_le_self _ hP.1.ne_zero
    have hu : r < 2^(j+1) := by
      rw [← hlog]
      exact Nat.lt_pow_succ_log_self (by decide) r
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,hu⟩,hP⟩
  calc
    _ = ∑ r∈G, (1:ℝ)/r := by simp only [G,F,sum_filter,primePairWeight]
    _ ≤ ∑ r∈pairShell m j, (1:ℝ)/r :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ H j := shell j

#print axioms summable_pair_weight_of_dyadic_cap

end Erdos1052ReciprocalTail
