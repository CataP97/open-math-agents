import ProductIndices

/-! Apply the coefficient identities to the actual squarefree factor in the reduction. -/

namespace Erdos1052WindowResidue

open Finset

noncomputable def primeIndices (D k : ℕ) : List ℕ :=
  D.primeFactors.toList.map (fun p => (p-1)/2^(k+1))

theorem shifted_prime {p k : ℕ} (prime : p.Prime) (multiple : 2^(k+1) ∣ p-1) :
    1 + 2^(k+1)*((p-1)/2^(k+1)) = p := by
  have split : 2^(k+1)*((p-1)/2^(k+1)) = p-1 := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel multiple
  rw [split]
  have positive := prime.pos
  omega

theorem product_prime_indices {D k : ℕ} (sf : Squarefree D)
    (progression : ∀ p∈D.primeFactors, 2^(k+1) ∣ p-1) :
    ((primeIndices D k).map (fun x => 1 + 2^(k+1)*x)).prod = D := by
  calc
    _ = ∏ p∈D.primeFactors, (1 + 2^(k+1)*((p-1)/2^(k+1))) := by
      rw [primeIndices, List.map_map, Finset.prod_map_toList]
      rfl
    _ = ∏ p∈D.primeFactors, p := Finset.prod_congr rfl
      (fun p hp => shifted_prime (Nat.prime_of_mem_primeFactors hp) (progression p hp))
    _ = D := Nat.prod_primeFactors_of_squarefree sf

private theorem residue_as_modEq {D k : ℕ} (residue : D % 2^(k+16) = 1+2^(k+15)) :
    D ≡ 1+2^(k+15) [MOD 2^(k+16)] := by
  have large : 1 < (2:ℕ)^(k+15) := one_lt_pow' (by decide) (by omega)
  have small : 1+(2:ℕ)^(k+15) < 2^(k+16) := by
    have modulus : (2:ℕ)^(k+16) = 2^(k+15)*2 := pow_succ 2 (k+15)
    rw [modulus]
    omega
  exact residue.trans (Nat.mod_eq_of_lt small).symm

theorem prime_indices_residue {D k : ℕ} (sf : Squarefree D)
    (progression : ∀ p∈D.primeFactors, 2^(k+1) ∣ p-1)
    (residue : D % 2^(k+16) = 1+2^(k+15)) :
    ((primeIndices D k).map (fun x => 1 + 2^(k+1)*x)).prod ≡
      1+2^(k+15) [MOD 2^(k+16)] := by
  rw [product_prime_indices sf progression]
  exact residue_as_modEq residue

private theorem window_nonempty {D k : ℕ} (sf : Squarefree D)
    (residue : D % 2^(k+16) = 1+2^(k+15)) : D.primeFactors.Nonempty := by
  apply Finset.nonempty_iff_ne_empty.mpr
  intro empty
  rcases Nat.primeFactors_eq_empty.mp empty with zero | one
  · exact sf.ne_zero zero
  · have big : 1 < (2:ℕ)^(k+16) := one_lt_pow' (by decide) (by omega)
    rw [one, Nat.mod_eq_of_lt big] at residue
    have pos : 0 < (2:ℕ)^(k+15) := by positivity
    omega

theorem squarefree_window_quadratic {D k : ℕ} (sf : Squarefree D) (depth : 7 ≤ k)
    (progression : ∀ p∈D.primeFactors, 2^(k+1) ∣ p-1)
    (residue : D % 2^(k+16) = 1+2^(k+15)) :
    (primeIndices D k).sum + 2^(k+1)*pairSum (primeIndices D k) ≡ 2^14 [MOD 2^15] :=
  shifted_product_indices depth _ (prime_indices_residue sf progression residue)

theorem squarefree_window_shallow {D k : ℕ} (sf : Squarefree D) (depth : 7 ≤ k)
    (shallow : k ≤ 13) (progression : ∀ p∈D.primeFactors, 2^(k+1) ∣ p-1)
    (residue : D % 2^(k+16) = 1+2^(k+15)) :
    (primeIndices D k).sum/2^(k+1) + pairSum (primeIndices D k) ≡
      2^(13-k) [MOD 2^(14-k)] :=
  shallow_index_residue depth shallow _ (prime_indices_residue sf progression residue)

theorem squarefree_window_linear {D k : ℕ} (sf : Squarefree D) (depth : 14 ≤ k)
    (progression : ∀ p∈D.primeFactors, 2^(k+1) ∣ p-1)
    (residue : D % 2^(k+16) = 1+2^(k+15)) :
    (primeIndices D k).sum ≡ 2^14 [MOD 2^15] :=
  linear_indices depth _ (prime_indices_residue sf progression residue)

theorem squarefree_window_factor_count {D k U : ℕ} (sf : Squarefree D) (depth : 7 ≤ k)
    (progression : ∀ p∈D.primeFactors, 2^(k+1) ∣ p-1)
    (residue : D % 2^(k+16) = 1+2^(k+15))
    (primeBound : ∀ p∈D.primeFactors, p ≤ 1 + 2^(k+1)*U) :
    2^min (k+1) 14 ≤ D.primeFactors.card * U := by
  have divisible := index_sum_dvd depth (primeIndices D k) (prime_indices_residue sf progression residue)
  have positive : 0 < (primeIndices D k).sum := by
    rw [primeIndices, Finset.sum_map_toList]
    apply Finset.sum_pos _ (window_nonempty sf residue)
    intro p hp
    have prime := Nat.prime_of_mem_primeFactors hp
    have equation := shifted_prime prime (progression p hp)
    by_contra no
    have z := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt no)
    simp only [z, Nat.mul_zero, Nat.add_zero] at equation
    exact prime.ne_one equation.symm
  have low := Nat.le_of_dvd positive divisible
  have entries (p : ℕ) (hp : p∈D.primeFactors) : (p-1)/2^(k+1) ≤ U := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(k+1) by positivity)
    have eq := shifted_prime (Nat.prime_of_mem_primeFactors hp) (progression p hp)
    have bound := primeBound p hp
    omega
  unfold primeIndices at low
  rw [Finset.sum_map_toList] at low
  have top : (∑ p∈D.primeFactors, (p-1)/2^(k+1)) ≤ ∑ _p∈D.primeFactors, U :=
    Finset.sum_le_sum entries
  exact low.trans (by simpa [Nat.mul_comm] using top)

theorem exists_large_window_prime {D k A : ℕ} (sf : Squarefree D) (depth : 7 ≤ k)
    (progression : ∀ p∈D.primeFactors, 2^(k+1) ∣ p-1)
    (residue : D % 2^(k+16) = 1+2^(k+15)) (factorCap : D.primeFactors.card ≤ A) :
    ∃ p, p.Prime ∧ p∣D ∧ 2^(k+1+min (k+1) 14) ≤ A*(p-1) := by
  let F := D.primeFactors
  let p := F.max' (window_nonempty sf residue)
  have hp : p∈F := F.max'_mem _
  have prime := Nat.prime_of_mem_primeFactors hp
  let B : ℕ := 2^(k+1)
  let U := (p-1)/B
  have scale : B*U = p-1 := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel (progression p hp)
  have upper (q : ℕ) (hq : q∈F) : q ≤ 1+B*U := by
    have eq : 1+B*U = p := shifted_prime prime (progression p hp)
    rw [eq]
    exact F.le_max' q hq
  have count := squarefree_window_factor_count sf depth progression residue upper
  refine ⟨p, prime, Nat.dvd_of_mem_primeFactors hp, ?_⟩
  calc
    2^(k+1+min (k+1) 14) = B*2^min (k+1) 14 := pow_add 2 (k+1) (min (k+1) 14)
    _ ≤ B*(F.card*U) := Nat.mul_le_mul_left _ count
    _ = F.card*(B*U) := by ring
    _ = F.card*(p-1) := by rw [scale]
    _ ≤ A*(p-1) := Nat.mul_le_mul_right _ factorCap

end Erdos1052WindowResidue

#print axioms Erdos1052WindowResidue.product_prime_indices
#print axioms Erdos1052WindowResidue.squarefree_window_quadratic
#print axioms Erdos1052WindowResidue.squarefree_window_shallow
#print axioms Erdos1052WindowResidue.squarefree_window_linear
#print axioms Erdos1052WindowResidue.squarefree_window_factor_count
#print axioms Erdos1052WindowResidue.exists_large_window_prime
