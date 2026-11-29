import RepeatedMass

/-! The extra simple odd primes must supply a narrow abundance interval. -/
namespace Erdos1052ThinSimpleMass

open Finset Erdos1052NonFermat Erdos1052WindowSupport Erdos1052WindowResidue

def remainingSimple (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  ((n.primeFactors.erase 2) \ mandatorySimplePrimes) \ S

def massCap : ℚ := 1073818813/1073741824

def massFloor : ℚ := massCap*(1-1/625000000)/(1+1/(2:ℚ)^23)

private theorem at_least_one (T : Finset ℕ) (e : ℕ→ℕ) : 1 ≤ mass T e := by
  unfold mass
  simpa only [prod_empty] using
    (prod_le_prod_of_subset_of_one_le (f := fun p : ℕ => 1+1/(p:ℚ)^e p)
      (empty_subset T) (by simp) (fun _ _ _ => le_add_of_nonneg_right (by positivity)))

theorem additional_simple_facts {n p : ℕ} {S : Finset ℕ}
    (repeated : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (hp : p∈remainingSimple n S) :
    p∈n.primeFactors ∧ p≠2 ∧ p∉mandatorySimplePrimes ∧ n.factorization p=1 := by
  obtain ⟨rest, outS⟩ := mem_sdiff.mp hp
  obtain ⟨odd, outM⟩ := mem_sdiff.mp rest
  obtain ⟨notTwo, present⟩ := mem_erase.mp odd
  obtain ⟨prime, divides, n0⟩ := Nat.mem_primeFactors.mp present
  have positive := prime.factorization_pos_of_dvd n0 divides
  have single : ¬2≤n.factorization p := fun e =>
    outS ((repeated p).mpr ⟨prime,notTwo,(prime.pow_dvd_iff_le_factorization n0).mpr e⟩)
  exact ⟨present,notTwo,outM,by omega⟩

theorem additional_simple_mass {n : ℕ} {S : Finset ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (known : mandatorySimplePrimes⊆n.primeFactors)
    (simple : ∀ p∈mandatorySimplePrimes, n.factorization p=1)
    (binaryDepth : 23≤n.factorization 2)
    (repeated : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (floor : ∀ p∈S, 25000≤p)
    (budget : (∏ p∈S, (1+5/(p:ℚ)))≤5001/5000) :
    massFloor ≤ mass (remainingSimple n S) n.factorization ∧
      mass (remainingSimple n S) n.factorization ≤ massCap := by
  have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), perfect.2.ne'⟩
  have knownOdd : mandatorySimplePrimes⊆n.primeFactors.erase 2 := by
    intro p hp
    exact mem_erase.mpr ⟨fun e => (by decide : 2∉mandatorySimplePrimes) (e ▸ hp), known hp⟩
  have twice (p : ℕ) (hp : p∈S) : 2≤n.factorization p := by
    obtain ⟨prime,_,square⟩ := (repeated p).mp hp
    exact (prime.pow_dvd_iff_le_factorization perfect.2.ne').mp square
  have repeatsOutside : S⊆(n.primeFactors.erase 2) \ mandatorySimplePrimes := by
    intro p hp
    obtain ⟨prime, odd, square⟩ := (repeated p).mp hp
    have divides : p∣n := (dvd_pow_self p (by decide : 2≠0)).trans square
    have present := Nat.mem_primeFactors.mpr ⟨prime,divides,perfect.2.ne'⟩
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨odd,present⟩, fun inM => ?_⟩
    have e := twice p hp
    rw [simple p inM] at e
    omega
  let simpleMass := mass (remainingSimple n S) n.factorization
  let repeatedMass := mass S n.factorization
  let binaryMass := 1+1/(2:ℚ)^(n.factorization 2)
  have balance := unitary_mass perfect
  unfold mass at balance
  rw [← prod_erase_mul _ _ two, ← prod_sdiff (s₂ := n.primeFactors.erase 2) knownOdd,
    ← prod_sdiff (s₂ := (n.primeFactors.erase 2) \ mandatorySimplePrimes) repeatsOutside] at balance
  change ((simpleMass*repeatedMass)*mass mandatorySimplePrimes n.factorization)*binaryMass=2 at balance
  rw [mandatory_mass simple] at balance
  have normalized : simpleMass*repeatedMass*binaryMass=massCap := by
    apply mul_right_cancel₀ (by norm_num : (2147483648/1073818813:ℚ)≠0)
    calc
      _ = ((simpleMass*repeatedMass)*(2147483648/1073818813:ℚ))*binaryMass := by ring
      _ = 2 := balance
      _ = _ := by norm_num [massCap]
  have simpleNonnegative : 0 ≤ simpleMass := (at_least_one _ _).trans' (by norm_num)
  have repeatedOne : 1 ≤ repeatedMass := at_least_one _ _
  have binaryOne : 1 ≤ binaryMass := le_add_of_nonneg_right (by positivity)
  have binaryCap : binaryMass ≤ 1+1/(2:ℚ)^23 := by
    exact add_le_add_right
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) binaryDepth)) 1
  have repeatBound : (1-(1:ℚ)/625000000)*repeatedMass ≤ 1 :=
    repeated_mass_le floor twice budget
  change massFloor ≤ simpleMass ∧ simpleMass ≤ massCap
  constructor
  · unfold massFloor
    apply (div_le_iff₀ (by positivity : 0<1+1/(2:ℚ)^23)).mpr
    calc
      _ = (simpleMass*binaryMass)*((1-(1:ℚ)/625000000)*repeatedMass) := by
        rw [← normalized]
        ring
      _ ≤ (simpleMass*binaryMass)*1 :=
        mul_le_mul_of_nonneg_left repeatBound (mul_nonneg simpleNonnegative (by linarith))
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left binaryCap simpleNonnegative
  · rw [← normalized]
    calc
      simpleMass = simpleMass*1 := (mul_one _).symm
      _ ≤ simpleMass*repeatedMass := mul_le_mul_of_nonneg_left repeatedOne simpleNonnegative
      _ = (simpleMass*repeatedMass)*1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left binaryOne (mul_nonneg simpleNonnegative (by linarith))

end Erdos1052ThinSimpleMass

#print axioms Erdos1052ThinSimpleMass.additional_simple_facts
#print axioms Erdos1052ThinSimpleMass.additional_simple_mass
