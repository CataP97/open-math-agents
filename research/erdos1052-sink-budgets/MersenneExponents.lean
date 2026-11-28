import Mathlib

/-! Bounds on the exponents of Mersenne primes in the specified branch. -/

namespace Erdos1052SinkBudgets

open Finset

/-- A finite set of integers of one parity has at least the weight
of the first equally many integers of that parity above its lower bound. -/
theorem sum_one_parity_lower (E : Finset ℕ) (t : ℕ)
    (hLow : ∀ e ∈ E, t ≤ e) (hParity : ∀ e ∈ E, e%2=t%2) :
    E.card^2+t*E.card ≤ (∑ e ∈ E, e)+E.card := by
  induction E using Finset.strongInductionOn generalizing t with
  | _ E ih =>
    by_cases hEmpty : E = ∅
    · subst E
      simp
    have hNonempty : E.Nonempty := nonempty_iff_ne_empty.mpr hEmpty
    let e := E.min' hNonempty
    have he : e ∈ E := min'_mem _ _
    have heLow := hLow e he
    have hNext (f : ℕ) (hf : f ∈ E.erase e) : t+2 ≤ f := by
      obtain ⟨hNe, hfE⟩ := mem_erase.mp hf
      have hMin : e ≤ f := min'_le _ _ hfE
      have hParityE := hParity e he
      have hParityF := hParity f hfE
      omega
    have hRemaining := ih (E.erase e) (erase_ssubset he) (t+2) hNext (by
      intro f hf
      have hEq := hParity f (mem_erase.mp hf).2
      omega)
    have hCard : E.card = (E.erase e).card+1 := by
      rw [card_erase_of_mem he]
      have hPos := hNonempty.card_pos
      omega
    have hSum : (∑ f ∈ E, f) = (∑ f ∈ E.erase e, f)+e :=
      (sum_erase_add E (fun x => x) he).symm
    rw [hCard, hSum]
    nlinarith only [hRemaining, heLow]

/-- The admissibility ratio gives a common floor on the repeated
prime set as soon as it has at least two members. -/
theorem admissible_prime_ge_2626 {S : Finset ℕ} (hCard : 2 ≤ S.card)
    (hDen : ∀ z ∈ S, S.card+3 ≤ z)
    (hProd : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    {z : ℕ} (hz : z ∈ S) : 2626 ≤ z := by
  let w (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-2-(S.card : ℚ))
  have hD (p) (hp : p ∈ S) : (0 : ℚ) < (p : ℚ)-2-(S.card : ℚ) := by
    have h := hDen p hp
    have hQ : (S.card : ℚ)+3 ≤ (p : ℚ) := by exact_mod_cast h
    linarith only [hQ]
  have hw (p) (hp : p ∈ S) : 1 ≤ w p := by
    apply (le_div_iff₀ (hD p hp)).mpr
    have hNon : (0 : ℚ) ≤ S.card := by positivity
    linarith only [hNon]
  have hRest : (1 : ℚ) ≤ ∏ p ∈ S.erase z, w p := calc
    _ = ∏ p ∈ S.erase z, (1 : ℚ) := by simp
    _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one) (fun p hp => hw p (mem_erase.mp hp).2)
  have hzBound : w z ≤ 2101/2097 := calc
    _ = w z*1 := (mul_one _).symm
    _ ≤ w z*(∏ p ∈ S.erase z, w p) := mul_le_mul_of_nonneg_left hRest (zero_le_one.trans (hw z hz))
    _ = ∏ p ∈ S, w p := mul_prod_erase S w hz
    _ ≤ _ := hProd
  have hCross := (div_le_iff₀ (hD z hz)).mp hzBound
  have hQ : (2 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hCard
  have hzQ : (2625 : ℚ) < (z : ℚ) := by linarith only [hCross, hQ]
  have hzN : 2625 < z := by exact_mod_cast hzQ
  omega

/-- The set of small primes present in the chosen Fermat-six branch. -/
def forcedSmallPrimes : Finset ℕ := {3, 5, 7, 19, 31, 223, 991, 1783}

/-- A Mersenne prime outside the forced small set has exponent at
least thirteen when no other prime below 1899 is available. -/
theorem extra_mersenne_exponent_ge_thirteen {q e : ℕ} (hq : q.Prime)
    (hPower : 1+q=2^e) (hOutside : q ∉ forcedSmallPrimes)
    (hSmall : q < 1899 → q = 2 ∨ q ∈ forcedSmallPrimes) : 13 ≤ e := by
  have hEq : q = mersenne e := by unfold mersenne; omega
  have he := Nat.Prime.of_mersenne (hEq ▸ hq)
  by_contra! hLt
  have hPrimeTable : ∀ r : Fin 13, r.val.Prime →
      r.val=2 ∨ r.val=3 ∨ r.val=5 ∨ r.val=7 ∨ r.val=11 := by decide +kernel
  have hCases := hPrimeTable ⟨e,hLt⟩ he
  dsimp at hCases
  rcases hCases with rfl | rfl | rfl | rfl | rfl
  · have hq3 : q=3 := by norm_num [mersenne] at hEq; exact hEq
    exact hOutside (by simp [forcedSmallPrimes, hq3])
  · have hq7 : q=7 := by norm_num [mersenne] at hEq; exact hEq
    exact hOutside (by simp [forcedSmallPrimes, hq7])
  · have hq31 : q=31 := by norm_num [mersenne] at hEq; exact hEq
    exact hOutside (by simp [forcedSmallPrimes, hq31])
  · have hq127 : q=127 := by norm_num [mersenne] at hEq; exact hEq
    have h := hSmall (by omega)
    simp [forcedSmallPrimes, hq127] at h
  · have hq2047 : q=2047 := by norm_num [mersenne] at hEq; exact hEq
    have hP : Nat.Prime 2047 := hq2047 ▸ hq
    have h23 := hP.eq_one_or_self_of_dvd 23 (by decide)
    omega

#print axioms sum_one_parity_lower
#print axioms admissible_prime_ge_2626
#print axioms extra_mersenne_exponent_ge_thirteen

end Erdos1052SinkBudgets
