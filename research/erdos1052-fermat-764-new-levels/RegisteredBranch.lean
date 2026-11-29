import CertifiedPeriods

/-! Applying the verified periods with the exact level used by the desk. -/

namespace Erdos1052Fermat764

/-- These symbolic exclusions require only the arithmetic premises of the
registered exponent-764 branch, even without its finite veto table. -/
theorem exclude_registered_level {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (hThree : n.factorization 3=764)
    (hDeep : padicValNat 2 n % 8192=0)
    (hPeriod : ∃ k ∈ allPeriods, k ∣ padicValNat 2 (padicValNat 2 n)) :
    ¬ (fermat (padicValNat 2 (padicValNat 2 n))).Prime := by
  let a := padicValNat 2 n
  let t := padicValNat 2 a
  have hBin : n.factorization 2=a := Nat.factorization_def n Nat.prime_two
  have ha : a≠0 := by
    intro hZero
    have hNoTwo : 2∉n.primeFactors := by
      intro hTwo
      have hVal := (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mp
        (Nat.dvd_of_mem_primeFactors hTwo)
      omega
    have hThreeMem : 3∈n.primeFactors := Nat.prime_three.mem_primeFactors
      ((Nat.prime_three.dvd_iff_one_le_factorization hn.2.ne').mpr (by rw [hThree]; decide))
      hn.2.ne'
    have hFilter : n.primeFactors.filter (fun p => p≠2)=n.primeFactors := by
      apply Finset.filter_true_of_mem
      intro p hp hEq
      exact hNoTwo (hEq ▸ hp)
    have hCount := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
    rw [hFilter] at hCount
    change n.primeFactors.card ≤ a+1 at hCount
    rw [hZero,zero_add] at hCount
    have hSingleton : ({3}:Finset ℕ)=n.primeFactors := Finset.eq_of_subset_of_card_le
      ((Finset.singleton_subset_iff).mpr hThreeMem) (by simpa using hCount)
    have hBalance := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
    rw [←hSingleton,Finset.prod_singleton,hThree] at hBalance
    have hThreePow : 3^764∣n :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mpr (by rw [hThree])
    have hSize := Nat.le_of_dvd hn.2 hThreePow
    have hPow : 1 < (3:ℕ)^764 := one_lt_pow' (by decide) (by decide)
    omega
  have hDvd : (2:ℕ)^13 ∣ a := by
    change 8192 ∣ padicValNat 2 n
    exact Nat.dvd_of_mod_eq_zero hDeep
  have hT : 13≤t := by
    have hV := (Nat.prime_two.pow_dvd_iff_le_factorization ha).mp hDvd
    simpa only [t,Nat.factorization_def _ Nat.prime_two] using hV
  have hOdd : Odd (ordCompl[2]a) := by
    have hNo := Nat.not_dvd_ordCompl Nat.prime_two ha
    rw [Nat.dvd_iff_mod_eq_zero] at hNo
    exact Nat.odd_iff.mpr (by omega)
  have hProd := Nat.ordProj_mul_ordCompl_eq_self a 2
  change 2^(a.factorization 2)*ordCompl[2]a=a at hProd
  rw [Nat.factorization_def a Nat.prime_two] at hProd
  have hB : Branch n t :=
    ⟨hn,hRep,hT,ordCompl[2]a,hOdd,hBin.trans hProd.symm⟩
  exact exclude_all hB (by rw [hThree]) hPeriod

#print axioms Erdos1052Fermat764.exclude_registered_level

end Erdos1052Fermat764
