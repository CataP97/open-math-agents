import SeedWindow

/-! A compatible progression for every fixed cutoff, together with the moving tail. -/

namespace Erdos396ConsecutiveQuartic

open Finset

private theorem endpoint_ge_parameter {u : ℕ} (hu : u%6=3) : u ≤ endpoint u := by
  have hU : 3 ≤ u := by omega
  have hU2 : 9 ≤ u^2 := Nat.pow_le_pow_left hU 2
  have h3u : 3*u ≤ u^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hU
  have h3 : 2*u ≤ u^2-3 := by omega
  have h4 : 3 ≤ u^2-4 := by omega
  have hh := Nat.mul_le_mul h3 h4
  rw [←(rows hu).2.1] at hh
  omega

/-- The same arbitrarily large members pay all primes below any fixed cutoff
and all primes above twice their parameter. -/
theorem cofinal_fixed_cutoff_carry (B L : ℕ) :
    ∃ u : ℕ, L ≤ u ∧ L ≤ endpoint u ∧ u%6=3 ∧
      ∀ p : ℕ, p.Prime → (p ≤ B ∨ 2*u<p) →
        ((endpoint u).descFactorial 3).factorization p ≤ (endpoint u).centralBinom.factorization p := by
  classical
  let A : ℕ := 600000
  let P := (Icc 7 B).filter Nat.Prime
  let W := ∏ q ∈ P, q
  have hA : 0<A := by dsimp only [A]; positivity
  have hW : 0<W := prod_pos (fun q hq => (mem_filter.mp hq).2.pos)
  have hC : A.Coprime W := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    have hqP := (mem_filter.mp hq).2
    have hqL := (mem_Icc.mp (mem_filter.mp hq).1).1
    have hNo : ¬q∣A := fun h => by
      have hPow : q∣(30:ℕ)^14 := h.trans (by decide +kernel)
      have hBad := hqP.dvd_factorial.mp ((hqP.dvd_of_dvd_pow hPow).trans (by decide : (30:ℕ)∣(5:ℕ).factorial))
      omega
    exact (hqP.coprime_iff_not_dvd.mpr hNo).symm
  let v := Nat.chineseRemainder hC 2 0
  let t := v.val+(A*W)*(L+3)
  let u := 6*t+3
  have htA : t ≡ 2 [MOD A] := by
    have hz : (A*W)*(L+3) ≡ 0 [MOD A] := Nat.modEq_zero_iff_dvd.mpr ((dvd_mul_right A W).mul_right _)
    simpa only [t,add_zero] using v.property.1.add hz
  have htW : W ∣ t := by
    have hz : (A*W)*(L+3) ≡ 0 [MOD W] := Nat.modEq_zero_iff_dvd.mpr ((dvd_mul_left W A).mul_right _)
    apply Nat.modEq_zero_iff_dvd.mp
    simpa only [t,add_zero] using v.property.2.add hz
  have htGe : L+3 ≤ t := (Nat.le_mul_of_pos_left _ (Nat.mul_pos hA hW)).trans (Nat.le_add_left _ _)
  have huGe : L ≤ u := by dsimp only [u]; omega
  have hu : u%6=3 := by dsimp only [u]; omega
  refine ⟨u,huGe,huGe.trans (endpoint_ge_parameter hu),hu,?_⟩
  intro p hp hpB
  rcases hpB with hBp | hTail
  swap
  · exact large_primes_pay hu hp hTail
  by_cases hsmall : p ≤ 5
  · have hp2 := hp.two_le
    have hpList : p = 2 ∨ p = 3 ∨ p = 5 := by
      interval_cases p <;> first | decide | norm_num at hp
    have hpW : p ∈ witnessPrimes := by rcases hpList with rfl | rfl | rfl <;> decide
    have hSmall := low_parameter_residues (by omega : 2 ≤ t) htA
    have hN : endpoint u ≡ 8177 [MOD p^sampleDepth p] := by
      rcases hpList with rfl | rfl | rfl
      · exact hSmall.1
      · exact hSmall.2.1
      · exact hSmall.2.2
    exact seed_digits_pay ((by decide : 3 ≤ 5).trans (rows hu).1) hp hpW hN
  · have hp6 : p≠6 := by intro h; rw [h] at hp; norm_num at hp
    have hpP : p∈P := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hBp⟩,hp⟩
    have pt := (dvd_prod_of_mem (fun q : ℕ => q) hpP).trans htW
    have hU : u ≡ 3 [MOD 6*p] := by
      obtain ⟨j,hj⟩ := pt
      change 6*t+3 ≡ 3 [MOD 6*p]
      rw [hj,←Nat.mul_assoc]
      exact Nat.ModEq.modulus_mul_add
    have hNot := residue_three_avoids hu hp (by omega) hU
    rw [Nat.factorization_eq_zero_of_not_dvd hNot]
    exact Nat.zero_le _

#print axioms cofinal_fixed_cutoff_carry

end Erdos396ConsecutiveQuartic
