import AdditionalMass
import WindowSupport

/-! An additional simple prime cannot use the already supplied small factors. -/
namespace Erdos1052ThinSimpleMass

open Finset Erdos1052WindowResidue Erdos1052WindowSupport
open private used_subset used_supply from WindowSupport

def availableMandatory : Finset ℕ := {223,607,7933}

theorem odd_successor_half_bound {p q : ℕ} (pOdd : Odd p) (qOdd : Odd q)
    (divides : q∣p+1) : 2*q≤p+1 := by
  obtain ⟨half, equal⟩ := even_iff_two_dvd.mp pOdd.add_one
  rw [equal] at divides ⊢
  have divisibility := (Nat.coprime_two_right.mpr qOdd).dvd_of_dvd_mul_left divides
  have positive : 0<half := by omega
  exact Nat.mul_le_mul_left 2 (Nat.le_of_dvd positive divisibility)

theorem additional_simple_successor {n p q : ℕ} {S : Finset ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (known : mandatorySimplePrimes⊆n.primeFactors)
    (simple : ∀ r∈mandatorySimplePrimes, n.factorization r=1)
    (repeated : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (floor : ∀ r∈S, 25000≤r)
    (source : p∈remainingSimple n S)
    (prime : q.Prime) (odd : q≠2) (small : q<25000) (divides : q∣p+1) :
    q∈availableMandatory ∨ q∈remainingSimple n S := by
  obtain ⟨present, _, outside, exponent⟩ := additional_simple_facts repeated source
  have qOdd := prime.odd_of_ne_two odd
  have oneSource : ({p}:Finset ℕ)⊆n.primeFactors := singleton_subset_iff.mpr present
  have supply : q∣∏ r∈({p}:Finset ℕ), component n r := by
    simpa only [prod_singleton, component, exponent, pow_one, add_comm] using divides
  have qn : q∣n := by
    have basic := two_batches_divide (P := ∅) perfect (empty_subset _) oneSource
      (by simp) (one_dvd _) supply (by simpa only [one_mul] using qOdd)
    simpa only [one_mul] using basic
  have qmem := Nat.mem_primeFactors.mpr ⟨prime, qn, perfect.2.ne'⟩
  by_cases mandatory : q∈mandatorySimplePrimes
  · left
    have noReserved : q∉usedPrimes := by
      intro used
      have fromReserved : q∣usedProduct := Finset.dvd_prod_of_mem (fun r : ℕ => r) used
      have joint := two_batches_divide perfect known oneSource
        (disjoint_singleton_right.mpr outside) (fromReserved.trans (used_supply simple))
        supply (qOdd.mul qOdd)
      have square : q^2∣n := by simpa only [pow_two] using joint
      have high := (prime.pow_dvd_iff_le_factorization perfect.2.ne').mp square
      rw [simple q (used_subset used)] at high
      omega
    have union : mandatorySimplePrimes⊆usedPrimes ∪ availableMandatory := by decide
    exact (mem_union.mp (union mandatory)).resolve_left noReserved
  · right
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨odd,qmem⟩,mandatory⟩,
      fun inside => (not_le_of_gt small) (floor q inside)⟩

end Erdos1052ThinSimpleMass

#print axioms Erdos1052ThinSimpleMass.odd_successor_half_bound
#print axioms Erdos1052ThinSimpleMass.additional_simple_successor
