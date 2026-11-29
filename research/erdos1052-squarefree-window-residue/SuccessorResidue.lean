import SquarefreeIndices
import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! The same index list controls the odd product of the simple prime successors. -/

namespace Erdos1052WindowResidue

open Finset

theorem successor_indices_congruence {k : ℕ} (depth : 8 ≤ k) (xs : List ℕ)
    (residue : (xs.map (fun x => 1+2^(k+1)*x)).prod ≡
      1+2^(k+15) [MOD 2^(k+16)]) :
    (xs.map (fun x => 1+2^k*x)).prod + (2^k)^2*pairSum xs ≡
      1+2^(k+14) [MOD 2^(k+15)] := by
  let b : ℕ := 2^k
  have cube : 2^(k+15) ∣ b^3 := by
    dsimp only [b]
    rw [← pow_mul]
    exact pow_dvd_pow 2 (by omega)
  have modulus : (2:ℕ)^(k+15) = b*2^15 := pow_add 2 k 15
  have shift : (2:ℕ)^(k+14) = b*2^14 := pow_add 2 k 14
  have twice : (2:ℕ)^(k+1) = b*2 := pow_succ 2 k
  have balance := (((shifted_product_indices (show 7 ≤ k by omega) xs residue).mul_left' b).add_left 1)
  rw [← shift, ← modulus] at balance
  calc
    _ ≡ (1 + b*(xs.sum + b*pairSum xs)) + b^2*pairSum xs [MOD 2^(k+15)] :=
      (product_mod_quadratic cube xs).add_right _
    _ = 1 + b*(xs.sum + 2^(k+1)*pairSum xs) := by rw [twice]; ring
    _ ≡ 1+2^(k+14) [MOD 2^(k+15)] := balance

def halfSuccessorProduct (D : ℕ) : ℕ := ∏ p∈D.primeFactors, (p+1)/2

private theorem half_successor_eq {p k : ℕ} (prime : p.Prime) (progression : 2^(k+1) ∣ p-1) :
    (p+1)/2 = 1+2^k*((p-1)/2^(k+1)) := by
  have peq := shifted_prime prime progression
  have scale : p+1 = 2*(1+2^k*((p-1)/2^(k+1))) := by
    calc
      _ = (1+2^(k+1)*((p-1)/2^(k+1)))+1 := congrArg (fun u : ℕ => u+1) peq.symm
      _ = _ := by
        nth_rw 1 [pow_succ]
        ring
  rw [scale, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private theorem product_half_successors {D k : ℕ} (progression : ∀ p∈D.primeFactors, 2^(k+1) ∣ p-1) :
    halfSuccessorProduct D = ((primeIndices D k).map (fun x => 1+2^k*x)).prod := by
  calc
    _ = ∏ p∈D.primeFactors, (1+2^k*((p-1)/2^(k+1))) :=
      Finset.prod_congr rfl (fun p hp => half_successor_eq (Nat.prime_of_mem_primeFactors hp) (progression p hp))
    _ = _ := by simp only [primeIndices, List.map_map, Finset.prod_map_toList, Function.comp_apply]

theorem window_successor_congruence {D k : ℕ} (sf : Squarefree D) (depth : 8 ≤ k)
    (progression : ∀ p∈D.primeFactors, 2^(k+1) ∣ p-1)
    (residue : D % 2^(k+16) = 1+2^(k+15)) :
    halfSuccessorProduct D+(2^k)^2*pairSum (primeIndices D k) ≡
      1+2^(k+14) [MOD 2^(k+15)] := by
  rw [product_half_successors progression]
  exact successor_indices_congruence depth _ (prime_indices_residue sf progression residue)

theorem high_depth_successor_congruence {D k : ℕ} (sf : Squarefree D) (depth : 15 ≤ k)
    (progression : ∀ p∈D.primeFactors, 2^(k+1) ∣ p-1)
    (residue : D % 2^(k+16) = 1+2^(k+15)) :
    halfSuccessorProduct D ≡ 1+2^(k+14) [MOD 2^(k+15)] := by
  have square : (2:ℕ)^(k+15) ∣ (2^k)^2 := by
    rw [← pow_mul]
    exact pow_dvd_pow 2 (by omega)
  have gone :
      halfSuccessorProduct D+(2^k)^2*pairSum (primeIndices D k) ≡
        halfSuccessorProduct D [MOD 2^(k+15)] := by
    have zero := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left square (pairSum (primeIndices D k)))
    simpa only [Nat.add_zero] using (Nat.ModEq.refl (halfSuccessorProduct D)).add zero
  exact gone.symm.trans (window_successor_congruence sf (show 8 ≤ k by omega) progression residue)

theorem high_depth_successors_are_divisor {n D k : ℕ} {S : Finset ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n) (depth : 15 ≤ k) (factor : D∣n)
    (sf : Squarefree D) (repeated : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (window : ∀ p, p.Prime → p∣D → p∉S ∧ 2^(k+1)∣p-1)
    (residue : D % 2^(k+16) = 1+2^(k+15)) :
    halfSuccessorProduct D ∣ n ∧ halfSuccessorProduct D ≡ 1+2^(k+14) [MOD 2^(k+15)] := by
  let P := D.primeFactors
  let f (p : ℕ) := 1+p^n.factorization p
  have n0 := perfect.2.ne'
  have localFacts (p : ℕ) (hp : p∈P) :
      p.Prime ∧ p≠2 ∧ p∣n ∧ p∉S ∧ 2^(k+1)∣p-1 := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have d := Nat.dvd_of_mem_primeFactors hp
    have there := window p prime d
    have nd : p ≠ 2 := by
      rintro rfl
      have p2 : (2:ℕ) ∣ 2^(k+1) := dvd_pow_self _ (by omega)
      exact (by decide : ¬ 2∣2-1) (p2.trans there.2)
    exact ⟨prime, nd, d.trans factor, there⟩
  have sub : P ⊆ n.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(localFacts p hp).1, (localFacts p hp).2.2.1, n0⟩
  have each (p : ℕ) (hp : p∈P) : (p+1)/2 ∣ f p := by
    obtain ⟨prime, nd, hd, notRepeated, _⟩ := localFacts p hp
    have positive := prime.factorization_pos_of_dvd n0 hd
    have cap : ¬ 2 ≤ n.factorization p := fun h =>
      notRepeated ((repeated p).mpr ⟨prime, nd, (prime.pow_dvd_iff_le_factorization n0).mpr h⟩)
    have exp : n.factorization p = 1 := by omega
    have even := even_iff_two_dvd.mp (prime.odd_of_ne_two nd).add_one
    change (p+1)/2 ∣ 1+p^n.factorization p
    rw [exp, pow_one, Nat.add_comm 1 p]
    exact ⟨2, (Nat.div_mul_cancel even).symm⟩
  have productDvd := (Finset.prod_dvd_prod_of_dvd _ _ each).trans (Finset.prod_dvd_prod_of_subset _ _ f sub)
  change halfSuccessorProduct D ∣ ∏ p∈n.primeFactors, (1+p^n.factorization p) at productDvd
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul perfect] at productDvd
  have congr := high_depth_successor_congruence sf depth (fun p hp => (localFacts p hp).2.2.2.2) residue
  have twoModulus : (2:ℕ) ∣ 2^(k+15) := dvd_pow_self _ (by omega)
  have halfShift : (2:ℕ) ∣ 2^(k+14) := dvd_pow_self _ (by omega)
  have targetOdd : 1+2^(k+14) ≡ 1 [MOD 2] := by
    simpa only [Nat.add_zero] using (Nat.modEq_zero_iff_dvd.mpr halfShift).add_left 1
  have odd : Odd (halfSuccessorProduct D) :=
    Nat.odd_iff.mpr ((Nat.ModEq.of_dvd twoModulus congr).trans targetOdd)
  exact ⟨(Nat.coprime_two_right.mpr odd).dvd_of_dvd_mul_left productDvd, congr⟩

end Erdos1052WindowResidue

#print axioms Erdos1052WindowResidue.successor_indices_congruence
#print axioms Erdos1052WindowResidue.window_successor_congruence
#print axioms Erdos1052WindowResidue.high_depth_successor_congruence
#print axioms Erdos1052WindowResidue.high_depth_successors_are_divisor
