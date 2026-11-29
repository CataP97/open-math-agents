import BinaryOrder
import ProgressionProduct

/-! A bound on the product of repeated prime powers supported by the non-Fermat quotient. -/

namespace Erdos1052NonFermat

open Finset

def fermat (s : ℕ) : ℕ := 2^(2^s)+1

def quotient (s m : ℕ) : ℕ := (2^(2^s*m)+1) / fermat s

def step (s : ℕ) : ℕ := if 2 ≤ s then 2^(s+2) else 2^(s+1)

theorem fermat_divides_seed {s m : ℕ} (odd : Odd m) : fermat s ∣ 2^(2^s*m)+1 := by
  simpa only [fermat, one_pow, pow_mul] using
    odd.nat_add_dvd_pow_add_pow (2^(2^s)) 1

private theorem divides_seed {s m : ℕ} (odd : Odd m) : quotient s m ∣ 2^(2^s*m)+1 :=
  Nat.div_dvd_of_dvd (fermat_divides_seed (s:=s) odd)

theorem repeated_quotient_modulus {s m p : ℕ} (odd : Odd m) (prime : p.Prime)
    (neTwo : p≠2) (divisor : p ∣ quotient s m) : step s ∣ p-1 := by
  have seed := divisor.trans (divides_seed odd)
  by_cases high : 2 ≤ s
  · rw [step, if_pos high]
    obtain ⟨d, _, _, dvd⟩ := advanced_seed_order high prime neTwo seed
    exact (dvd_mul_right _ d).trans dvd
  · rw [step, if_neg high]
    obtain ⟨d, _, _, dvd⟩ := binary_seed_order prime neTwo seed
    exact (dvd_mul_right _ d).trans dvd

private theorem step_large {s : ℕ} (hs : 1 ≤ s) : 3 ≤ step s := by
  unfold step
  split
  · have h : 4 ≤ (2:ℕ)^(s+2) := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 2 ≤ s+2 by omega))
    omega
  · have h : 4 ≤ (2:ℕ)^(s+1) := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 2 ≤ s+1 by omega))
    omega

private theorem progression_point {K p : ℕ} (hp : 2 ≤ p) (dv : K ∣ p-1) :
    ∃ i : ℕ, p=K*(i+1)+1 := by
  obtain ⟨j, eq⟩ := dv
  have jpos : 0 < j := by
    by_contra! no
    have hz : j=0 := by omega
    simp [hz] at eq
    omega
  refine ⟨j-1, ?_⟩
  rw [show j-1+1=j by omega]
  omega

/-- The bound is uniform in the odd multiplier, the support size and the exponents. -/
theorem repeated_quotient_mass {s m : ℕ} (hs : 1 ≤ s) (odd : Odd m)
    (R : Finset ℕ) (e : ℕ→ℕ)
    (primes : ∀ p ∈ R, p.Prime ∧ p≠2 ∧ 2 ≤ e p) :
    mass (R.filter (fun p => p ∣ quotient s m)) e ≤
      1+2/((step s:ℚ)*((step s:ℚ)+2)) := by
  apply progression_mass (step_large hs)
  · intro p hp
    obtain ⟨inside, divide⟩ := mem_filter.mp hp
    obtain ⟨prime, neTwo, _⟩ := primes p inside
    exact progression_point prime.two_le (repeated_quotient_modulus odd prime neTwo divide)
  · exact fun p hp => (primes p (mem_filter.mp hp).1).2.2

end Erdos1052NonFermat

#print axioms Erdos1052NonFermat.fermat_divides_seed
#print axioms Erdos1052NonFermat.repeated_quotient_modulus
#print axioms Erdos1052NonFermat.repeated_quotient_mass
