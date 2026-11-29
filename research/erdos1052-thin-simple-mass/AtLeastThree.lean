import SmallWindows

/-! Two additional simple odd primes cannot fill the identified abundance interval. -/
namespace Erdos1052ThinSimpleMass

open Finset Erdos1052NonFermat Erdos1052WindowSupport Erdos1052WindowResidue

theorem three_additional_simple_primes {n : ℕ} {S : Finset ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (known : mandatorySimplePrimes⊆n.primeFactors)
    (simple : ∀ p∈mandatorySimplePrimes, n.factorization p=1)
    (binaryDepth : 23≤n.factorization 2)
    (repeated : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (floor : ∀ p∈S, 25000≤p)
    (budget : (∏ p∈S, (1+5/(p:ℚ)))≤5001/5000) :
    3≤(remainingSimple n S).card := by
  classical
  let T := remainingSimple n S
  have massBounds := additional_simple_mass perfect known simple binaryDepth repeated floor budget
  change massFloor ≤ mass T n.factorization ∧ mass T n.factorization ≤ massCap at massBounds
  have facts {p : ℕ} (hp : p∈T) :=
    additional_simple_facts repeated hp
  have simpleProduct : mass T n.factorization=(∏ r∈T, (1+1/(r:ℚ))) := by
    unfold mass
    exact prod_congr rfl (fun r hr => by rw [(facts hr).2.2.2,pow_one])
  change 3≤T.card
  by_contra! few
  have atMost : T.card≤2 := by omega
  have someSmall : ∃ p∈T, p≤28000 := by
    by_contra! none
    have roof : (∏ r∈T, (1+1/(r:ℚ)))≤(1+1/(28000:ℚ))^T.card := by
      rw [← Finset.prod_const]
      apply prod_le_prod (fun _ _ => by positivity)
      intro r hr
      have large : (28000:ℚ)≤r := by exact_mod_cast (none r hr).le
      exact add_le_add_right (one_div_le_one_div_of_le (by norm_num) large) 1
    rw [simpleProduct] at massBounds
    have second := pow_le_pow_right₀ (by norm_num : 1≤1+1/(28000:ℚ)) atMost
    exact (not_le_of_gt (by decide +kernel : (1+1/(28000:ℚ))^2 < massFloor))
      (massBounds.1.trans (roof.trans second))
  obtain ⟨small,smallMem,smallCap⟩ := someSmall
  have nonempty : T.Nonempty := ⟨small,smallMem⟩
  let p := T.min' nonempty
  have pMem : p∈T := min'_mem _ _
  have pCap : p≤28000 := (min'_le _ _ smallMem).trans smallCap
  have pPrime := Nat.prime_of_mem_primeFactors (facts pMem).1
  have pOdd := pPrime.odd_of_ne_two (facts pMem).2.1
  have pLow : 13947≤p := by
    have lower := extra_primepower_lower perfect known simple (facts pMem).1 (facts pMem).2.2.1
    simpa only [(facts pMem).2.2.2,pow_one] using lower
  have pAllowed (r : ℕ) (prime : r.Prime) (notTwo : r≠2) (d : r∣p+1) :
      r∈availableMandatory := by
    have half := odd_successor_half_bound pOdd (prime.odd_of_ne_two notTwo) d
    have inside := additional_simple_successor perfect known simple repeated floor pMem
      prime notTwo (by omega) d
    apply inside.resolve_right
    intro hp
    have le : p≤r := min'_le _ _ hp
    have p2 := pPrime.two_le
    omega
  have pValue := first_candidate pPrime pLow (pCap.trans (by decide)) pAllowed
  have eraseCard : (T.erase p).card≤1 := by
    rw [card_erase_of_mem pMem]
    omega
  by_cases more : (T.erase p).Nonempty
  · obtain ⟨q, qErase⟩ := more
    obtain ⟨different, qMem⟩ := mem_erase.mp qErase
    have eraseEq : T.erase p={q} := (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr qErase) (by simpa using eraseCard)).symm
    have form : T=insert p {q} := by
      simpa only [eraseEq] using (insert_erase pMem).symm
    have pairMass : mass T n.factorization=(1+1/(19423:ℚ))*(1+1/(q:ℚ)) := by
      rw [simpleProduct,form,prod_insert (by simpa using different.symm : p∉({q}:Finset ℕ)),
        prod_singleton,pValue]
      norm_num
    have qPrime := Nat.prime_of_mem_primeFactors (facts qMem).1
    have qPositive : (0:ℚ)<q := by exact_mod_cast qPrime.pos
    have qLow : 49468≤q := by
      by_contra! smallQ
      have capQ : (q:ℚ)≤49467 := by exact_mod_cast (show q≤49467 by omega)
      have massAtLeast : (1+1/(19423:ℚ))*(1+1/(49467:ℚ)) ≤ mass T n.factorization := by
        rw [pairMass]
        exact mul_le_mul_of_nonneg_left (add_le_add_right (one_div_le_one_div_of_le qPositive capQ) 1)
          (by norm_num)
      exact (not_le_of_gt (by decide +kernel :
        massCap < (1+1/(19423:ℚ))*(1+1/(49467:ℚ)))) (massAtLeast.trans massBounds.2)
    have qCap : q≤49765 := by
      by_contra! largeQ
      have floorQ : (49766:ℚ)≤q := by exact_mod_cast (show 49766≤q by omega)
      have massAtMost : mass T n.factorization≤(1+1/(19423:ℚ))*(1+1/(49766:ℚ)) := by
        rw [pairMass]
        exact mul_le_mul_of_nonneg_left (add_le_add_right (one_div_le_one_div_of_le (by norm_num) floorQ) 1)
          (by norm_num)
      exact (not_le_of_gt (by decide +kernel :
        (1+1/(19423:ℚ))*(1+1/(49766:ℚ)) < massFloor)) (massBounds.1.trans massAtMost)
    have qAllowed (r : ℕ) (prime : r.Prime) (notTwo : r≠2) (d : r∣q+1) :
        r∈insert 19423 availableMandatory := by
      have half := odd_successor_half_bound (qPrime.odd_of_ne_two (facts qMem).2.1)
        (prime.odd_of_ne_two notTwo) d
      rcases additional_simple_successor perfect known simple repeated floor qMem
          prime notTwo (by omega) d with mandatory | remaining
      · exact mem_insert_of_mem mandatory
      · have rNe : r≠q := by omega
        change r∈T at remaining
        rw [form, mem_insert, mem_singleton] at remaining
        exact mem_insert.mpr (Or.inl ((remaining.resolve_right rNe).trans pValue))
    exact no_second_candidate qPrime qLow qCap qAllowed
  · have empty : T.erase p=∅ := not_nonempty_iff_eq_empty.mp more
    have form : T={p} := by simpa [empty] using (insert_erase pMem).symm
    have oneMass : mass T n.factorization=1+1/(19423:ℚ) := by
      rw [simpleProduct, form, prod_singleton, pValue]
      norm_num
    rw [oneMass] at massBounds
    exact (not_le_of_gt (by decide +kernel : 1+1/(19423:ℚ) < massFloor)) massBounds.1

end Erdos1052ThinSimpleMass

#print axioms Erdos1052ThinSimpleMass.three_additional_simple_primes
