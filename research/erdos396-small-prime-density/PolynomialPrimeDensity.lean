import PrimePowerPolynomialRoots
import PolynomialPrimeResidues

/-! Relative small-prime failure density along any nonconstant natural polynomial. -/

namespace Erdos396PolynomialPrimeDensity

open Finset Polynomial Erdos396SmallPrimeDensity Erdos396QuadraticPrimeDensity

private theorem cardinality_le_residue_image_times_lifts {p k r : ℕ} (hp : 0 < p)
    (hr : r ≤ k) (T : Finset ℕ) (hT : T ⊆ range (p^k)) :
    T.card ≤ p^(k-r) * (T.image fun x => x % p^r).card := by
  rw [← card_range (n := p^(k-r)),←card_product]
  apply card_le_card_of_injOn (fun x : ℕ => (x/p^r,x%p^r))
  · intro x hx
    have hxLt := mem_range.mp (hT hx)
    have hQuot : x/p^r < p^(k-r) := (Nat.div_lt_iff_lt_mul (pow_pos hp _)).mpr (by
      rwa [←pow_add,Nat.sub_add_cancel hr])
    exact mem_product.mpr ⟨mem_range.mpr hQuot,mem_image.mpr ⟨x,hx,rfl⟩⟩
  · intro x _ y _ he
    obtain ⟨hQ,hR⟩ := Prod.mk.inj he
    rw [← Nat.div_add_mod x (p^r),← Nat.div_add_mod y (p^r),hQ,hR]

/-- For a fixed prime, the fraction of parameters whose polynomial
endpoints fail the valuation comparison tends to zero. -/
theorem polynomial_fixed_prime_failures_density_zero {p : ℕ} (hp : p.Prime)
    (F : Polynomial ℕ) (hF : 0 < F.natDegree) (W L : ℕ) :
    ∃ T : ℕ, ∀ N ≥ T, L * ((range N).filter fun t =>
      (F.eval t).centralBinom.factorization p <
        ((F.eval t).descFactorial W).factorization p).card ≤ N := by
  let D := F.derivative.map (Nat.castRingHom ℤ)
  have hDer : F.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr hF.ne'
  have hD : D ≠ 0 := (Polynomial.map_ne_zero_iff (Nat.cast_injective (R := ℤ))).mpr hDer
  have hLead : D.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hD
  let d := D.natDegree
  let r := 4*L*d+1
  let j := D.leadingCoeff.natAbs+r+1
  let k := d*r+j
  let M := p^k
  let R := (range M).filter fun t => M ∣ F.derivative.eval t
  have hrk : r ≤ k := by dsimp [k,j]; omega
  have hAbs : D.leadingCoeff.natAbs < p^j := by
    have hj : D.leadingCoeff.natAbs ≤ j := by dsimp [j]; omega
    exact (hj.trans_lt Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp.two_le _)
  have hDvd : ¬ (p : ℤ)^j ∣ D.leadingCoeff := by
    intro h
    have hNat : p^j ∣ D.leadingCoeff.natAbs := by
      simpa only [Int.natAbs_pow,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h
    exact hAbs.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hLead) hNat)
  have hRoots (t) (ht : t ∈ R) :
      (p : ℤ)^(d*r+j) ∣ D.eval (t : ℤ) := by
    have htD : p^k ∣ F.derivative.eval t := (mem_filter.mp ht).2
    have htE : D.eval (t : ℤ) = ((F.derivative.eval t : ℕ) : ℤ) :=
      Polynomial.eval_map_apply (Nat.castRingHom ℤ) t
    rw [htE]
    exact_mod_cast htD
  have hClasses : (R.image fun t => t % p^r).card ≤ d :=
    polynomial_near_root_class_count hp r j D hDvd R hRoots
  have hLifts := cardinality_le_residue_image_times_lifts hp.pos hrk R
    (fun _ ht => (mem_filter.mp ht).1)
  have hPower : 4*L*d ≤ p^r := by
    have h : 4*L*d ≤ r := Nat.le_succ _
    exact (h.trans_lt Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hp.two_le _)
  have hSmall : 4*L*R.card ≤ M := calc
    _ ≤ 4*L*(p^(k-r)*(R.image fun t => t%p^r).card) := Nat.mul_le_mul_left _ hLifts
    _ = p^(k-r)*(4*L*(R.image fun t => t%p^r).card) := by ring
    _ ≤ p^(k-r)*(4*L*d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hClasses)
    _ ≤ p^(k-r)*p^r := Nat.mul_le_mul_left _ hPower
    _ = M := by rw [←pow_add,Nat.sub_add_cancel hrk]
  refine eventually_sparse_of_residue_classes
    (fun t => (F.eval t).centralBinom.factorization p <
      ((F.eval t).descFactorial W).factorization p) (pow_pos hp.pos k) R hSmall ?_
  intro a ha
  have hGood : ¬p^k ∣ F.derivative.eval a := fun haD =>
    (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,haD⟩)
  obtain ⟨C,hFib⟩ := polynomial_good_class_fibers hp F a k hGood
  exact eventually_fixed_prime_along hp hFib W (4*L)

/-- The relative estimate holds simultaneously for every fixed finite set
of primes along any nonconstant polynomial over the natural numbers. -/
theorem polynomial_finite_prime_failures_density_zero (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (F : Polynomial ℕ) (hF : 0 < F.natDegree) (W L : ℕ) :
    ∃ T : ℕ, ∀ N ≥ T, L * ((range N).filter fun t => ∃ p ∈ P,
      (F.eval t).centralBinom.factorization p <
        ((F.eval t).descFactorial W).factorization p).card ≤ N :=
  finite_prime_failures_density_zero_of_each P F.eval W L fun p hp =>
    polynomial_fixed_prime_failures_density_zero (hP p hp) F hF W (L*P.card)

#print axioms polynomial_fixed_prime_failures_density_zero
#print axioms polynomial_finite_prime_failures_density_zero


/-- The quartic search family from the width-eighteen endpoint search. -/
def quarticEndpoint (t : ℕ) : ℕ := ((t^2-69)^2-16)/128

private noncomputable def quarticClassPolynomial (a : ℕ) : Polynomial ℕ :=
  let E := a^2-69
  C ((E^2-16)/128) + monomial 1 (4*E*a) + monomial 2 (512*a^2+256*E) +
    monomial 3 (65536*a) + monomial 4 2097152

private theorem quartic_class_positive_degree (a : ℕ) :
    0 < (quarticClassPolynomial a).natDegree := by
  have hCoeff : (quarticClassPolynomial a).coeff 4 = 2097152 := by
    simp [quarticClassPolynomial,coeff_monomial]
  have hDeg : 4 ≤ (quarticClassPolynomial a).natDegree :=
    le_natDegree_of_ne_zero (by rw [hCoeff]; decide)
  omega

private theorem quartic_class_eq (a x : ℕ) (ha : 9 ≤ a) :
    quarticEndpoint (a+128*x) = (quarticClassPolynomial a).eval x := by
  let E := a^2-69
  have ha2 : 81 ≤ a^2 := Nat.pow_le_pow_left ha 2
  have hE : 12 ≤ E := by dsimp [E]; omega
  have hE2 : 16 ≤ E^2 := (by decide : 16 ≤ 12^2).trans (Nat.pow_le_pow_left hE 2)
  have hIn : (a+128*x)^2-69 = E+(256*a*x+16384*x^2) := by
    have he : (a+128*x)^2 = (256*a*x+16384*x^2)+a^2 := by ring
    rw [he,Nat.add_sub_assoc (by omega : 69 ≤ a^2)]
    exact Nat.add_comm _ _
  let delta := 2097152*x^4+(65536*a)*x^3+(512*a^2+256*E)*x^2+(4*E*a)*x
  have hExp : (E+(256*a*x+16384*x^2))^2 = 128*delta+E^2 := by
    unfold delta
    ring
  unfold quarticEndpoint
  rw [hIn,hExp,Nat.add_sub_assoc hE2,Nat.mul_add_div (by decide : 0 < 128)]
  simp only [quarticClassPolynomial, eval_add, eval_C, eval_monomial]
  change delta+(E^2-16)/128 =
    (E^2-16)/128+(4*E*a)*x^1+(512*a^2+256*E)*x^2+(65536*a)*x^3+2097152*x^4
  unfold delta
  ring

/-- For the quartic search family, fixed-prime failures have relative
density zero among all odd parameters at least nine. -/
theorem quartic_odd_parameter_failures_density_zero (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (W L : ℕ) :
    ∃ T : ℕ, ∀ N ≥ T, L * ((range N).filter fun t => ∃ p ∈ P,
      (quarticEndpoint (9+2*t)).centralBinom.factorization p <
        ((quarticEndpoint (9+2*t)).descFactorial W).factorization p).card ≤ N := by
  refine eventually_sparse_of_residue_classes (M:=64)
    (fun t => ∃ p ∈ P, (quarticEndpoint (9+2*t)).centralBinom.factorization p <
      ((quarticEndpoint (9+2*t)).descFactorial W).factorization p) (by decide) ∅ (by simp) ?_
  intro a _
  have he (t : ℕ) : 9+2*(a+64*t) = (9+2*a)+128*t := by ring
  simp_rw [he,quartic_class_eq _ _ (by omega : 9 ≤ 9+2*a)]
  exact polynomial_finite_prime_failures_density_zero P hP (quarticClassPolynomial (9+2*a))
    (quartic_class_positive_degree _) W (4*L)

#print axioms quartic_odd_parameter_failures_density_zero


/-- There is a growing prime cutoff for which the union of failures
still occupies a vanishing fraction of polynomial parameters. -/
theorem polynomial_moving_prime_cutoff (F : Polynomial ℕ) (hF : 0 < F.natDegree)
    (W : ℕ) : ∃ C : ℕ → ℕ, Monotone C ∧
      (∀ b, ∃ T : ℕ, ∀ N ≥ T, b ≤ C N) ∧
      ∀ N, C N * ((range N).filter fun t => ∃ p : ℕ, p ≤ C N ∧ p.Prime ∧
        (F.eval t).centralBinom.factorization p <
          ((F.eval t).descFactorial W).factorization p).card ≤ N := by
  let P (b : ℕ) := (range (b+1)).filter Nat.Prime
  have hex (b : ℕ) := polynomial_finite_prime_failures_density_zero (P b)
    (fun p hp => (mem_filter.mp hp).2) F hF W b
  choose threshold hThreshold using hex
  let candidates (N : ℕ) := (range (N+1)).filter fun b => threshold b ≤ N
  let C (N : ℕ) := (candidates N).sup id
  refine ⟨C,?_,?_,?_⟩
  · intro a b h
    apply sup_mono
    intro u hu
    obtain ⟨huR,huT⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp huR).trans_le (Nat.succ_le_succ h)),huT.trans h⟩
  · intro b
    refine ⟨max (threshold b) b,fun N hN => ?_⟩
    exact Finset.le_sup (s := candidates N) (f := id)
      (mem_filter.mpr ⟨mem_range.mpr (by omega),(le_max_left _ _).trans hN⟩)
  · intro N
    by_cases h0 : C N = 0
    · simp [h0]
    have hNE : (candidates N).Nonempty := by
      by_contra! h
      exact h0 (by simp [C,h])
    obtain ⟨b,hb,he⟩ := exists_mem_eq_sup (candidates N) hNE id
    have he' : C N = b := he
    have hc : C N ∈ candidates N := by rwa [he']
    have hBound := hThreshold (C N) N (mem_filter.mp hc).2
    simpa only [P,mem_filter,mem_range,Nat.lt_succ_iff,and_assoc] using hBound

#print axioms polynomial_moving_prime_cutoff

end Erdos396PolynomialPrimeDensity
