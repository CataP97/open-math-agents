import BalanceForest

/-! A smaller terminal budget for the exact-semiprime shifts. -/

namespace Erdos1052FixedCoreLeaves

open Finset

noncomputable def semiprimeShell (S : Finset ℕ) (A D : ℕ) : Finset ℕ := by
  classical
  exact (shell S A).filter fun q =>
    ∃ p r : ℕ, p∈S ∧ r∈S ∧ p≠r ∧ D≤p ∧ D≤r ∧ ordCompl[2](q+1)=p*r

/-- Two large children per exact-semiprime successor give two distinct
terminals below the quotient of the shell bound by twice the threshold. -/
theorem balanced_semiprime_shell {c a u : ℕ} {S : Finset ℕ} (A D : ℕ)
    (hD : 0<D) (hc : c≠0) (hS : ∀ p ∈ S, p.Prime ∧ p≠2 ∧ ¬p∣2^a*c)
    (hEq : u*(∏ q ∈ S, (q+1))=(2*(2^a*c))*(∏ q ∈ S, q)) :
    2*(semiprimeShell S A D).card ≤
      (primeExponentsThrough ((2*A+1)/(2*D))).card+c.primeFactorsList.length := by
  classical
  let B := (2*A+1)/(2*D)
  have hSub : semiprimeShell S A D ⊆ shell S A := fun _ h => (mem_filter.mp h).1
  refine (two_branch_shell_card (B := B) hSub
    (fun p hp => ⟨(hS p hp).1,(hS p hp).2.1⟩) (right_unique_of_balance hS hEq) ?_).trans
    (balanced_terminal_card B hc (fun p hp => (hS p hp).1) hEq)
  intro q hq
  obtain ⟨hqShell,p,r,hp,hr,hNe,hPD,hRD,hExact⟩ := mem_filter.mp hq
  obtain ⟨hqS,_,hqHigh⟩ := mem_filter.mp hqShell
  have hDvd : p*r ∣ q+1 := hExact ▸ Nat.ordCompl_dvd (q+1) 2
  have hOdd := Nat.odd_iff.mp ((hS q hqS).1.odd_of_ne_two (hS q hqS).2.1)
  have hEven : 2∣q+1 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  have hVal := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero q)).mp hEven
  have hPow : 2 ≤ ordProj[2](q+1) := by
    simpa using Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hVal
  have hProd : 2*(p*r) ≤ q+1 := by
    calc
      _ ≤ ordProj[2](q+1)*(p*r) := Nat.mul_le_mul_right _ hPow
      _ = _ := by rw [←hExact,Nat.ordProj_mul_ordCompl_eq_self]
  have hCap : 2*(p*r) ≤ 2*A+1 := hProd.trans (by omega)
  have hTwoD : 0 < 2*D := by omega
  have hPB : p≤B := (Nat.le_div_iff_mul_le hTwoD).mpr (calc
    p*(2*D) ≤ p*(2*r) := Nat.mul_le_mul_left p (Nat.mul_le_mul_left 2 hRD)
    _ = 2*(p*r) := by ac_rfl
    _ ≤ 2*A+1 := hCap)
  have hRB : r≤B := (Nat.le_div_iff_mul_le hTwoD).mpr (calc
    r*(2*D) ≤ r*(2*p) := Nat.mul_le_mul_left r (Nat.mul_le_mul_left 2 hPD)
    _ = 2*(p*r) := by ac_rfl
    _ ≤ 2*A+1 := hCap)
  exact ⟨p,r,hNe,⟨hp,hqS,(dvd_mul_right p r).trans hDvd⟩,
    ⟨hr,hqS,(dvd_mul_left r p).trans hDvd⟩,hPB,hRB⟩

#print axioms Erdos1052FixedCoreLeaves.balanced_semiprime_shell

end Erdos1052FixedCoreLeaves
