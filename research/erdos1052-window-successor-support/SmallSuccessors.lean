import WindowSupport
import ReciprocalBudget

/-! Apply the reciprocal budget to the half-successors in the high-depth window. -/

namespace Erdos1052WindowSupport

open Finset Erdos1052WindowResidue

theorem small_successor_primes {n D q : ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (known : mandatorySimplePrimes ⊆ n.primeFactors)
    (simple : ∀ p∈mandatorySimplePrimes, n.factorization p=1)
    (repeatedLarge : ∀ p∈n.primeFactors, p≠2 → 2≤n.factorization p → 25000≤p)
    (combined : (usedProduct*D)*halfSuccessorProduct D ∣ n)
    (separate : Nat.Coprime (usedProduct*D) (halfSuccessorProduct D))
    (prime : q.Prime) (odd : q≠2) (small : q<13947)
    (hDiv : q ∣ halfSuccessorProduct D) : q=223 ∨ q=607 ∨ q=7933 := by
  have n0 := perfect.2.ne'
  have qn : q∣n := hDiv.trans ((show halfSuccessorProduct D ∣
      (usedProduct*D)*halfSuccessorProduct D from ⟨usedProduct*D,Nat.mul_comm _ _⟩).trans combined)
  have qmem := Nat.mem_primeFactors.mpr ⟨prime,qn,n0⟩
  have qsmall : q∈mandatorySimplePrimes := by
    by_contra no
    have exp_p := prime.factorization_pos_of_dvd n0 qn
    have exp_le : ¬2≤n.factorization q := by
      intro two
      have h := repeatedLarge q qmem odd two
      omega
    have e : n.factorization q=1 := by omega
    have lower := extra_primepower_lower perfect known simple qmem no
    rw [e,pow_one] at lower
    omega
  have notSpent : q∉usedPrimes := by
    intro hp
    have dq : q∣usedProduct := Finset.dvd_prod_of_mem (fun p : ℕ => p) hp
    have both := Nat.dvd_gcd (dvd_mul_of_dvd_left dq D) hDiv
    rw [separate.gcd_eq_one] at both
    exact prime.not_dvd_one both
  have subset : mandatorySimplePrimes ⊆ usedPrimes ∪ ({223,607,7933}:Finset ℕ) := by decide
  have rest := (mem_union.mp (subset qsmall)).resolve_left notSpent
  simpa only [mem_insert,mem_singleton] using rest

theorem generation_window_prime_lower {n D p : ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (known : mandatorySimplePrimes ⊆ n.primeFactors)
    (simple : ∀ q∈mandatorySimplePrimes, n.factorization q=1)
    (repeatedLarge : ∀ q∈n.primeFactors, q≠2 → 2≤n.factorization q → 25000≤q)
    (combined : (usedProduct*D)*halfSuccessorProduct D ∣ n)
    (separate : Nat.Coprime (usedProduct*D) (halfSuccessorProduct D))
    (hp : p∈D.primeFactors) (progress : (2:ℕ)^11∣p-1) : 27893≤p := by
  classical
  let A := (p+1)/2
  have pp := Nat.prime_of_mem_primeFactors hp
  have p2pos := pp.two_le
  have pOdd : p≠2 := fun e => (by decide : ¬ (2:ℕ)^11∣2-1) (e ▸ progress)
  have pEvenShift : 2∣p+1 := even_iff_two_dvd.mp (pp.odd_of_ne_two pOdd).add_one
  have Aodd : Odd A := half_shift_odd (k:=10) pp (by decide) progress
  have Agt : 1<A := by dsimp [A]; omega
  have Apos : 0<A := by omega
  have Ad : A∣halfSuccessorProduct D :=
    Finset.dvd_prod_of_mem (fun x : ℕ => (x+1)/2) hp
  by_contra! smallP
  have Alow : A<13947 := by dsimp [A]; omega
  have allowed (q : ℕ) (prime : q.Prime) (divisor : q∣A) :
      q=223 ∨ q=607 ∨ q=7933 := by
    have qodd : q≠2 := by
      rintro rfl
      exact Aodd.not_two_dvd_nat divisor
    exact small_successor_primes perfect known simple repeatedLarge combined separate
      prime qodd ((Nat.le_of_dvd Apos divisor).trans_lt Alow) (divisor.trans Ad)
  obtain ⟨q,qPrime,qA⟩ := Nat.exists_prime_and_dvd (show A≠1 by omega)
  have qAllowed := allowed q qPrime qA
  have qMin : 223≤q := by rcases qAllowed with h | h | h <;> omega
  obtain ⟨m,hm⟩ := qA
  have mLow : m<223 := by
    by_contra! big
    have ge := Nat.mul_le_mul qMin big
    omega
  have mOne : m=1 := by
    by_contra notOne
    obtain ⟨r,rPrime,rd⟩ := Nat.exists_prime_and_dvd notOne
    have mPos : 0 < m := by
      by_contra! zero
      have eq : m=0 := by omega
      simp [eq] at hm
      omega
    have rLe := Nat.le_of_dvd mPos rd
    have rA : r∣A := rd.trans ⟨q,by simpa [Nat.mul_comm] using hm⟩
    rcases allowed r rPrime rA with h | h | h <;> omega
  have Aq : A=q := by simpa [mOne] using hm
  have pEq : p+1=2*q := by
    have e := Nat.div_mul_cancel pEvenShift
    change A*2=p+1 at e
    omega
  rcases qAllowed with h | h | h
  · have e : p=445 := by omega
    exact (by decide : ¬ (2:ℕ)^11∣445-1) (e ▸ progress)
  · have e : p=1213 := by omega
    exact (by decide : ¬ (2:ℕ)^11∣1213-1) (e ▸ progress)
  · have e : p=15865 := by omega
    exact (by decide : ¬ (2:ℕ)^11∣15865-1) (e ▸ progress)

end Erdos1052WindowSupport

#print axioms Erdos1052WindowSupport.small_successor_primes
#print axioms Erdos1052WindowSupport.generation_window_prime_lower
