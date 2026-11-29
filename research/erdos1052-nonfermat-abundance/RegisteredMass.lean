import SeedMass
import FormalConjectures.ErdosProblems.«1052»

/-! Identify the repeated quotient support with the gcd in the registered step. -/

namespace Erdos1052NonFermat

open Finset

def repeated (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)

def registeredQuotient (n : ℕ) : ℕ :=
  (2^(n.factorization 2)+1) / (2^(2^(n.factorization 2).factorization 2)+1)

def marked (n : ℕ) : Finset ℕ :=
  (repeated n).filter (fun p => p ∣ registeredQuotient n)

theorem repeated_exponent {n p : ℕ} (hp : p ∈ repeated n) :
    p.Prime ∧ p≠2 ∧ 2 ≤ n.factorization p := by
  obtain ⟨inside,neTwo,neOne⟩ := mem_filter.mp hp
  obtain ⟨prime,dvd,nz⟩ := Nat.mem_primeFactors.mp inside
  have positive := prime.factorization_pos_of_dvd nz dvd
  exact ⟨prime,neTwo,by omega⟩

theorem marked_primes {n p : ℕ} (hp : p ∈ marked n) :
    p.Prime ∧ p≠2 ∧ 2 ≤ n.factorization p :=
  repeated_exponent (mem_filter.mp hp).1

private theorem repeated_quotient_eq (n : ℕ) :
    let a := n.factorization 2
    registeredQuotient n = quotient (a.factorization 2) (ordCompl[2] a) := by
  dsimp [registeredQuotient, quotient, fermat]
  rw [Nat.ordProj_mul_ordCompl_eq_self (n.factorization 2) 2]

theorem marked_mass {n : ℕ} (ha : 0 < n.factorization 2) (even : Even (n.factorization 2)) :
    let s := (n.factorization 2).factorization 2
    mass (marked n) n.factorization ≤ 1+2/((step s:ℚ)*((step s:ℚ)+2)) := by
  let a := n.factorization 2
  have hs : 1 ≤ a.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization ha.ne').mp
      (by simpa only [pow_one] using even_iff_two_dvd.mp even)
  have odd : Odd (ordCompl[2] a) :=
    Nat.not_even_iff_odd.mp (fun h => Nat.not_dvd_ordCompl Nat.prime_two ha.ne'
      (even_iff_two_dvd.mp h))
  have massBound := repeated_quotient_mass hs odd (repeated n) n.factorization
    (fun _ hp => repeated_exponent hp)
  dsimp only
  unfold marked
  rw [repeated_quotient_eq]
  exact massBound

theorem gcd_support (n : ℕ) :
    (Nat.gcd (∏ p ∈ repeated n, p^(n.factorization p)) (registeredQuotient n)).primeFactors =
      marked n := by
  let C := ∏ p ∈ repeated n, p^(n.factorization p)
  let Q := registeredQuotient n
  have c0 : C ≠ 0 := prod_ne_zero_iff.mpr (fun p hp =>
    pow_ne_zero _ (repeated_exponent hp).1.ne_zero)
  have g0 : Nat.gcd C Q ≠ 0 := by
    intro z
    have h := Nat.gcd_dvd_left C Q
    rw [z] at h
    exact c0 (by simpa using h)
  ext p
  change p ∈ (Nat.gcd C Q).primeFactors ↔ p ∈ (repeated n).filter (fun r => r ∣ Q)
  rw [Nat.mem_primeFactors, mem_filter]
  constructor
  · intro ⟨prime,dvd,_⟩
    have dc := dvd.trans (Nat.gcd_dvd_left C Q)
    obtain ⟨r, hr, hp⟩ := (Prime.dvd_finsetProd_iff prime.prime _).mp dc
    have eq := (Nat.prime_dvd_prime_iff_eq prime (repeated_exponent hr).1).mp
      (prime.dvd_of_dvd_pow hp)
    exact ⟨eq.symm ▸ hr, dvd.trans (Nat.gcd_dvd_right C Q)⟩
  · intro ⟨inside,dq⟩
    obtain ⟨prime,_,big⟩ := repeated_exponent inside
    have dv : p ∣ p^(n.factorization p) :=
      dvd_pow_self p (by omega : n.factorization p≠0)
    exact ⟨prime, Nat.dvd_gcd (dv.trans (dvd_prod_of_mem _ inside)) dq, g0⟩

/-- This is the exact support of the registered gcd, with the original exponents. -/
theorem registered_gcd_mass {n : ℕ} (ha : 0 < n.factorization 2)
    (even : Even (n.factorization 2)) :
    let s := (n.factorization 2).factorization 2
    let c := ∏ p ∈ repeated n, p^(n.factorization p)
    mass (Nat.gcd c (registeredQuotient n)).primeFactors n.factorization ≤
      1+2/((step s:ℚ)*((step s:ℚ)+2)) := by
  dsimp
  rw [gcd_support]
  exact marked_mass ha even

end Erdos1052NonFermat

#print axioms Erdos1052NonFermat.marked_mass
#print axioms Erdos1052NonFermat.gcd_support
#print axioms Erdos1052NonFermat.registered_gcd_mass
