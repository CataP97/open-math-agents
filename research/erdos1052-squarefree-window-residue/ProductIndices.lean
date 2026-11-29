import Mathlib

/-! Modular expansion of a product of factors in one power-of-two progression. -/

namespace Erdos1052WindowResidue

def pairSum : List ℕ → ℕ
  | [] => 0
  | x :: tail => x * tail.sum + pairSum tail

theorem product_expansion (b : ℕ) (xs : List ℕ) :
    ∃ remainder : ℕ, (xs.map (fun x => 1 + b*x)).prod =
      1 + b*xs.sum + b^2*pairSum xs + b^3*remainder := by
  induction xs with
  | nil => exact ⟨0, by simp [pairSum]⟩
  | cons x tail ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r + x*pairSum tail + b*x*r, ?_⟩
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pairSum]
    rw [hr]
    ring

theorem product_mod_quadratic {m b : ℕ} (vanishes : m ∣ b^3) (xs : List ℕ) :
    (xs.map (fun x => 1 + b*x)).prod ≡ 1 + b*(xs.sum + b*pairSum xs) [MOD m] := by
  obtain ⟨r, hr⟩ := product_expansion b xs
  rw [hr, show 1 + b*xs.sum + b^2*pairSum xs = 1 + b*(xs.sum + b*pairSum xs) by ring]
  have zero : b^3*r ≡ 0 [MOD m] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left vanishes r)
  simpa only [Nat.add_zero] using (Nat.ModEq.refl (1 + b*(xs.sum + b*pairSum xs))).add zero

theorem shifted_product_indices {k : ℕ} (depth : 7 ≤ k) (xs : List ℕ)
    (residue : (xs.map (fun x => 1 + 2^(k+1)*x)).prod ≡
      1 + 2^(k+15) [MOD 2^(k+16)]) :
    xs.sum + 2^(k+1)*pairSum xs ≡ 2^14 [MOD 2^15] := by
  let b : ℕ := 2^(k+1)
  have vanish : 2^(k+16) ∣ b^3 := by
    dsimp [b]
    rw [← pow_mul]
    exact pow_dvd_pow 2 (by omega)
  have modFactor : (2:ℕ)^(k+16) = b * 2^15 := by
    exact pow_add 2 (k+1) 15
  have shift : (2:ℕ)^(k+15) = b * 2^14 := by
    exact pow_add 2 (k+1) 14
  have combined := (product_mod_quadratic vanish xs).symm.trans residue
  rw [shift, modFactor] at combined
  have divided := (Nat.ModEq.add_left_cancel' 1 combined)
  exact Nat.ModEq.mul_left_cancel' (show b ≠ 0 by dsimp [b]; positivity) divided

theorem index_sum_dvd {k : ℕ} (depth : 7 ≤ k) (xs : List ℕ)
    (residue : (xs.map (fun x => 1 + 2^(k+1)*x)).prod ≡
      1 + 2^(k+15) [MOD 2^(k+16)]) :
    2^min (k+1) 14 ∣ xs.sum := by
  let t := min (k+1) 14
  have modDvd : (2:ℕ)^t ∣ 2^15 := pow_dvd_pow _ ((min_le_right _ _).trans (by decide))
  have corrDvd : (2:ℕ)^t ∣ 2^(k+1)*pairSum xs :=
    dvd_mul_of_dvd_left (pow_dvd_pow 2 (min_le_left _ _)) _
  have targetDvd : (2:ℕ)^t ∣ 2^14 := pow_dvd_pow _ (min_le_right _ _)
  have reduced := Nat.ModEq.of_dvd modDvd (shifted_product_indices depth xs residue)
  have remove : xs.sum + 2^(k+1)*pairSum xs ≡ xs.sum [MOD 2^t] := by
    simpa only [Nat.add_zero] using
      (Nat.ModEq.refl xs.sum).add (Nat.modEq_zero_iff_dvd.mpr corrDvd)
  exact Nat.modEq_zero_iff_dvd.mp (remove.symm.trans
    (reduced.trans (Nat.modEq_zero_iff_dvd.mpr targetDvd)))

theorem shallow_index_residue {k : ℕ} (depth : 7 ≤ k) (shallow : k ≤ 13) (xs : List ℕ)
    (residue : (xs.map (fun x => 1 + 2^(k+1)*x)).prod ≡
      1 + 2^(k+15) [MOD 2^(k+16)]) :
    xs.sum/2^(k+1) + pairSum xs ≡ 2^(13-k) [MOD 2^(14-k)] := by
  let b : ℕ := 2^(k+1)
  have divisible := index_sum_dvd depth xs residue
  rw [min_eq_left (show k+1 ≤ 14 by omega)] at divisible
  have exactSum : b*(xs.sum/b) = xs.sum := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel divisible
  have modFactor : (2:ℕ)^15 = b*2^(14-k) :=
    (congrArg (fun j : ℕ => (2:ℕ)^j) (show 15=k+1+(14-k) by omega)).trans
      (pow_add 2 (k+1) (14-k))
  have targetFactor : (2:ℕ)^14 = b*2^(13-k) :=
    (congrArg (fun j : ℕ => (2:ℕ)^j) (show 14=k+1+(13-k) by omega)).trans
      (pow_add 2 (k+1) (13-k))
  have expanded := shifted_product_indices depth xs residue
  change xs.sum + b*pairSum xs ≡ 2^14 [MOD 2^15] at expanded
  rw [← exactSum, ← Nat.mul_add, targetFactor, modFactor] at expanded
  exact Nat.ModEq.mul_left_cancel' (show b ≠ 0 by dsimp [b]; positivity) expanded

theorem linear_indices {k : ℕ} (depth : 14 ≤ k) (xs : List ℕ)
    (residue : (xs.map (fun x => 1 + 2^(k+1)*x)).prod ≡
      1 + 2^(k+15) [MOD 2^(k+16)]) :
    xs.sum ≡ 2^14 [MOD 2^15] := by
  have square := shifted_product_indices (show 7 ≤ k by omega) xs residue
  have multiple : 2^15 ∣ (2:ℕ)^(k+1) * pairSum xs :=
    dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 15 ≤ k+1 by omega)) _
  have strip : xs.sum + 2^(k+1)*pairSum xs ≡ xs.sum [MOD 2^15] := by
    simpa only [Nat.add_zero] using
      (Nat.ModEq.refl xs.sum).add (Nat.modEq_zero_iff_dvd.mpr multiple)
  exact strip.symm.trans square

theorem linear_indices_sum_ge {k : ℕ} (depth : 14 ≤ k) (xs : List ℕ)
    (residue : (xs.map (fun x => 1 + 2^(k+1)*x)).prod ≡
      1 + 2^(k+15) [MOD 2^(k+16)]) :
    2^14 ≤ xs.sum := by
  have eq := linear_indices depth xs residue
  change xs.sum % 2^15 = 2^14 % 2^15 at eq
  rw [← show 2^14 % 2^15 = (2:ℕ)^14 by decide, ← eq]
  exact Nat.mod_le _ _

end Erdos1052WindowResidue

#print axioms Erdos1052WindowResidue.product_expansion
#print axioms Erdos1052WindowResidue.product_mod_quadratic
#print axioms Erdos1052WindowResidue.shifted_product_indices
#print axioms Erdos1052WindowResidue.index_sum_dvd
#print axioms Erdos1052WindowResidue.shallow_index_residue
#print axioms Erdos1052WindowResidue.linear_indices
#print axioms Erdos1052WindowResidue.linear_indices_sum_ge
