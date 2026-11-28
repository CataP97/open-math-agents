import OutputModeratePrimeDensity
import Mathlib.Algebra.Polynomial.Roots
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

private theorem quartic_class_degree (a : ℕ) : (quarticClassPolynomial a).natDegree = 4 := by
  have hCoeff : (quarticClassPolynomial a).coeff 4 = 2097152 := by
    simp [quarticClassPolynomial,coeff_monomial]
  refine le_antisymm ?_ (le_natDegree_of_ne_zero (by rw [hCoeff]; decide))
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro m hm
  have h0 : m ≠ 0 := by omega
  have h1 : 1 ≠ m := by omega
  have h2 : 2 ≠ m := by omega
  have h3 : 3 ≠ m := by omega
  have h4 : 4 ≠ m := by omega
  simp only [quarticClassPolynomial,coeff_add,coeff_C,coeff_monomial,if_neg h0,if_neg h1,
    if_neg h2,if_neg h3,if_neg h4,zero_add]

private theorem quartic_class_leadingCoeff (a : ℕ) :
    (quarticClassPolynomial a).leadingCoeff = 2097152 := by
  rw [leadingCoeff,quartic_class_degree]
  simp [quarticClassPolynomial,coeff_monomial]

private theorem quartic_class_positive_degree (a : ℕ) :
    0 < (quarticClassPolynomial a).natDegree := by
  rw [quartic_class_degree]
  decide

private theorem quartic_inner_expand (a x : ℕ) (ha : 9 ≤ a) :
    (a+128*x)^2-69 = (a^2-69)+(256*a*x+16384*x^2) := by
  have ha2 : 81 ≤ a^2 := Nat.pow_le_pow_left ha 2
  have he : (a+128*x)^2 = (256*a*x+16384*x^2)+a^2 := by ring
  rw [he,Nat.add_sub_assoc (by omega : 69 ≤ a^2)]
  exact Nat.add_comm _ _

private theorem quartic_class_eq (a x : ℕ) (ha : 9 ≤ a) :
    quarticEndpoint (a+128*x) = (quarticClassPolynomial a).eval x := by
  let E := a^2-69
  have ha2 : 81 ≤ a^2 := Nat.pow_le_pow_left ha 2
  have hE : 12 ≤ E := by dsimp [E]; omega
  have hE2 : 16 ≤ E^2 := (by decide : 16 ≤ 12^2).trans (Nat.pow_le_pow_left hE 2)
  have hIn := quartic_inner_expand a x ha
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

/-- A residue value has at most as many preimages as the degree of the
polynomial, provided the degree does not drop modulo the prime. -/
private theorem polynomial_shifted_root_count {p : ℕ} (hp : p.Prime)
    (P : Polynomial ℕ) (hP : 0 < P.natDegree) (hLead : ¬ p ∣ P.leadingCoeff)
    (i : ℕ) : ((range p).filter fun r => P.eval r % p = i).card ≤ P.natDegree := by
  let : Fact p.Prime := ⟨hp⟩
  let Q := P.map (Nat.castRingHom (ZMod p))
  have hZ : (Nat.castRingHom (ZMod p)) P.leadingCoeff ≠ 0 :=
    hLead ∘ (ZMod.natCast_eq_zero_iff P.leadingCoeff p).mp
  have hDegree : Q.natDegree = P.natDegree := natDegree_map_of_leadingCoeff_ne_zero _ hZ
  have hPositive : 0 < Q.degree := natDegree_pos_iff_degree_pos.mp (by rwa [hDegree])
  let R := (Q - C (i : ZMod p)).roots
  calc
    _ ≤ R.toFinset.card := by
      apply card_le_card_of_injOn (fun r : ℕ => (r : ZMod p))
      · intro r hr
        have hi := (mem_filter.mp hr).2
        have hEval : Q.eval (r : ZMod p) = (i : ZMod p) := by
          rw [show Q.eval (r : ZMod p) = ((P.eval r : ℕ) : ZMod p) from
            Polynomial.eval_map_apply (Nat.castRingHom (ZMod p)) r,
            ← ZMod.natCast_mod (P.eval r) p, hi]
        exact Multiset.mem_toFinset.mpr ((mem_roots_sub_C hPositive).mpr hEval)
      · intro r hr s hs he
        have hv := congrArg ZMod.val he
        rwa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hr).1),
          ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hs).1)] at hv
    _ ≤ R.card := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := card_roots_sub_C' hPositive
    _ = _ := hDegree

theorem polynomial_good_prime {p W : ℕ} (hp : p.Prime)
    (P : Polynomial ℕ) (hP : 0 < P.natDegree) (hWidth : W ≤ p)
    (hLead : ¬ p ∣ P.leadingCoeff)
    (hUnit : ∀ r < p, P.eval r % p < W → ¬ p ∣ P.derivative.eval r) :
    Erdos396OutputTails.GoodPrime P.eval W P.natDegree p := by
  classical
  refine ⟨hp,hWidth,polynomial_eval_residue P p,?_,fun r hr => ?_⟩
  · exact Erdos396OutputTails.root_classes_card_of_each
      (fun i _ => polynomial_shifted_root_count hp P hP hLead i)
  · obtain ⟨hrRange,hrGood⟩ := mem_filter.mp hr
    exact polynomial_quotient_fibers_of_unit_derivative hp P r
      (hUnit r (mem_range.mp hrRange) hrGood)

/-- Exponentially small moderate-prime failure density when all shifted
endpoint roots have unit derivative outside a fixed cutoff. -/
theorem polynomial_moderate_prime_density (P : Polynomial ℕ) (hP : 0 < P.natDegree)
    {W T d k : ℕ} (hd : 2 ≤ d) (hk : 2*k+1 ≤ d)
    (hT : 2 ≤ T) (hSquareT : 2^k*(2*(P.natDegree*W)) ≤ T) (hWidth : W ≤ T)
    (hGood : ∀ p, p.Prime → T < p → ¬ p ∣ P.leadingCoeff ∧
      ∀ r < p, P.eval r % p < W → ¬ p ∣ P.derivative.eval r) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2^k *
      (Erdos396OutputTails.moderateFailures P.eval W N d).card ≤ (208*(P.natDegree*W)+2)*N := by
  let S := (range (T+1)).filter Nat.Prime
  have hFixed := polynomial_finite_prime_failures_density_zero S
    (fun p hp => (mem_filter.mp hp).2) P hP W (2^k)
  exact Erdos396OutputTails.moderate_prime_density_weighted hd hk hT hSquareT
    (fun p hp hpT => polynomial_good_prime hp P hP (hWidth.trans hpT.le)
      (hGood p hp hpT).1 (hGood p hp hpT).2) hFixed

#print axioms polynomial_good_prime
#print axioms polynomial_moderate_prime_density

/-- The only residues of the square of an odd parameter modulo sixteen. -/
theorem square_mod_sixteen_of_odd {t : ℕ} (ht : Odd t) :
    t^2%16=1 ∨ t^2%16=9 := by
  have ht2 : (t%16)%2=1 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ (16:ℕ))]
    exact Nat.odd_iff.mp ht
  have hTable : ∀ u : Fin 16, u.val%2=1 → u.val^2%16=1 ∨ u.val^2%16=9 := by
    decide +kernel
  have h := hTable ⟨t%16,Nat.mod_lt _ (by decide)⟩ ht2
  simpa only [← Nat.pow_mod] using h

private theorem quartic_endpoint_identity {t : ℕ} (ht : Odd t) (ht9 : 9 ≤ t) :
    128*quarticEndpoint t+16 = (t^2-69)^2 := by
  let u := t^2-69
  let k := u/16
  have ht2 : 81 ≤ t^2 := Nat.pow_le_pow_left ht9 2
  have hu : u = u%16+16*k := (Nat.mod_add_div u 16).symm
  have huMod : u%16=4 ∨ u%16=12 := by
    dsimp only [u]
    rcases square_mod_sixteen_of_odd ht with h | h
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  have hSquare : ∃ q : ℕ, u^2 = 128*q+16 := by
    rcases huMod with h | h
    · refine ⟨2*k^2+k,?_⟩
      conv_lhs => rw [hu,h]
      ring
    · refine ⟨2*k^2+3*k+1,?_⟩
      conv_lhs => rw [hu,h]
      ring
  obtain ⟨q,hq⟩ := hSquare
  change 128*((u^2-16)/128)+16 = u^2
  rw [hq,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

private theorem quartic_class_derivative (a x : ℕ) (ha : 9 ≤ a) :
    (quarticClassPolynomial a).derivative.eval x = 4*(a+128*x)*((a+128*x)^2-69) := by
  rw [quartic_inner_expand a x ha]
  simp only [quarticClassPolynomial, derivative_add, derivative_C, derivative_monomial,
    eval_add, eval_zero, eval_monomial, Nat.reduceSub]
  ring

private theorem quartic_class_unit_at_offset {a p r : ℕ} (ha : 9 ≤ a) (haOdd : Odd a)
    (hp : p.Prime) (hpLarge : 4761 < p) (hRoot : (quarticClassPolynomial a).eval r % p < 18) :
    ¬ p ∣ (quarticClassPolynomial a).derivative.eval r := by
  let : Fact p.Prime := ⟨hp⟩
  let t := a+128*r
  let u := t^2-69
  let i := (quarticClassPolynomial a).eval r % p
  have hOdd : Odd t := Nat.odd_iff.mpr (by dsimp [t]; have := Nat.odd_iff.mp haOdd; omega)
  have h9 : 9 ≤ t := ha.trans (Nat.le_add_right _ _)
  have hSpan : u+69 = t^2 := Nat.sub_add_cancel
    (show 69 ≤ t^2 from (by decide : 69 ≤ 9^2).trans (Nat.pow_le_pow_left h9 2))
  have hSize : 128*i+16 < p := by change i < 18 at hRoot; omega
  have hEndpoint := quartic_endpoint_identity hOdd h9
  change 128*quarticEndpoint (a+128*r)+16 = u^2 at hEndpoint
  rw [quartic_class_eq a r ha] at hEndpoint
  have hEval := congrArg (fun n : ℕ => (n : ZMod p)) hEndpoint
  have hi : (((quarticClassPolynomial a).eval r : ℕ) : ZMod p) = (i : ZMod p) :=
    (ZMod.natCast_mod _ _).symm
  push_cast at hEval
  rw [hi] at hEval
  have hVal {c : ℕ} (hc : c < p) (he : 128*(i : ZMod p)+16 = (c : ZMod p)) :
      128*i+16 = c := by
    have he' : ((128*i+16 : ℕ) : ZMod p) = (c : ZMod p) := by
      push_cast
      exact he
    have hh := congrArg ZMod.val he'
    rwa [ZMod.val_natCast_of_lt hSize,ZMod.val_natCast_of_lt hc] at hh
  have hFour : (4 : ZMod p) ≠ 0 := by
    intro hz
    exact (by omega : ¬ p ≤ 4) (Nat.le_of_dvd (by decide)
      ((ZMod.natCast_eq_zero_iff 4 p).mp hz))
  intro hDiv
  rw [quartic_class_derivative a r ha] at hDiv
  change p ∣ 4*t*u at hDiv
  have hDer := (ZMod.natCast_eq_zero_iff (4*t*u) p).mpr hDiv
  push_cast at hDer
  rcases mul_eq_zero.mp hDer with hT | hU
  · have htZ := (mul_eq_zero.mp hT).resolve_left hFour
    have huZ := congrArg (fun n : ℕ => (n : ZMod p)) hSpan
    push_cast at huZ
    rw [htZ] at huZ
    have hNeg : (u : ZMod p) = -(69 : ZMod p) := by linear_combination huZ
    have hCritical : 128*(i : ZMod p)+16 = ((4761 : ℕ) : ZMod p) := by
      rw [hEval,hNeg]
      norm_num
    have hImpossible := hVal hpLarge hCritical
    change i < 18 at hRoot
    omega
  · have hCritical : 128*(i : ZMod p)+16 = ((0 : ℕ) : ZMod p) := by
      rw [hEval,hU]
      simp
    have hImpossible := hVal hp.pos hCritical
    omega

/-- In each fixed odd class modulo 128, the rejected fraction for
primes with `p^d ≤ N` is eventually at most `14978 / 2^⌊(d-1)/2⌋`. -/
theorem quartic_class_moderate_prime_density {a d : ℕ}
    (ha : 9 ≤ a) (haOdd : Odd a) (hd : 2 ≤ d) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2^((d-1)/2) *
      (Erdos396OutputTails.moderateFailures (fun t => quarticEndpoint (a+128*t)) 18 N d).card ≤
        14978*N := by
  let k := (d-1)/2
  let T := 2^k*(2*(4*18))+4762
  have hk : 2*k+1 ≤ d := by dsimp only [k]; omega
  have hSquareT : 2^k*(2*((quarticClassPolynomial a).natDegree*18)) ≤ T := by
    rw [quartic_class_degree]
    exact Nat.le_add_right _ _
  have h := polynomial_moderate_prime_density (quarticClassPolynomial a)
    (quartic_class_positive_degree a) hd hk (by dsimp [T]; omega) hSquareT
    (by dsimp [T]; omega) fun p hp hpT => by
      have hpLarge : 4761 < p := by dsimp only [T] at hpT; omega
      refine ⟨?_,fun r _ hRoot => quartic_class_unit_at_offset ha haOdd hp hpLarge hRoot⟩
      rw [quartic_class_leadingCoeff,show (2097152:ℕ)=2^21 by decide]
      intro hDiv
      exact (by omega : ¬p ≤ 2) (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hDiv))
  have hEq : (fun t => quarticEndpoint (a+128*t)) = (quarticClassPolynomial a).eval :=
    funext fun t => quartic_class_eq a t ha
  simpa only [k,hEq,quartic_class_degree,Nat.reduceMul,Nat.reduceAdd] using h

#print axioms quartic_class_moderate_prime_density

set_option maxRecDepth 1024 in
/-- Combine all 64 odd classes. The extra power of the prime pays for
passing from the whole sample to a class of size at most `(N+63)/64`. -/
theorem quartic_odd_moderate_prime_density {d : ℕ} (hd : 2 ≤ d) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2^((d-1)/2) *
      (Erdos396OutputTails.moderateFailures (fun t => quarticEndpoint (9+2*t))
        18 N (d+1)).card ≤ 14978*(N+63) := by
  classical
  have hLocal (a : ℕ) := quartic_class_moderate_prime_density (a := 9+2*a)
    (by omega) (Nat.odd_iff.mpr (by omega)) hd
  choose threshold hThreshold using hLocal
  let L := (range 64).sup threshold
  refine ⟨max (64*L) (64*64^d),fun N hN => ?_⟩
  let M := (N+63)/64
  let K := 2^((d-1)/2)
  have hM : N ≤ 64*M := by dsimp [M]; omega
  have hRounded : 64*M ≤ N+63 := by dsimp [M]; omega
  have hSmallN : 64*64^d ≤ N := (le_max_right _ _).trans hN
  have hLargeN : 64*L ≤ N := (le_max_left _ _).trans hN
  have hCut {p : ℕ} (hp : p^(d+1) ≤ N) : p^d ≤ M := by
    refine Nat.le_of_mul_le_mul_left (c := 64) ?_ (by decide)
    by_cases hLarge : 64 ≤ p
    · exact (Nat.mul_le_mul_right _ hLarge).trans (by rw [← pow_succ']; exact hp.trans hM)
    · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : p ≤ 64) d)).trans
        (hSmallN.trans hM)
  let F (a : ℕ) :=
    (Erdos396OutputTails.moderateFailures (fun u => quarticEndpoint ((9+2*a)+128*u))
      18 M d).image fun u => a+64*u
  have hCover : Erdos396OutputTails.moderateFailures
      (fun t => quarticEndpoint (9+2*t)) 18 N (d+1) ⊆ (range 64).biUnion F := by
    intro t ht
    rw [Erdos396OutputTails.moderateFailures,mem_filter] at ht
    obtain ⟨htRange,htWindow,p,hp,hpCut,hBad⟩ := ht
    let a := t%64
    let u := t/64
    have htEq : t = a+64*u := (Nat.mod_add_div t 64).symm
    have hu : u < M := by
      have htn := mem_range.mp htRange
      dsimp only [u,a] at htEq ⊢
      omega
    have hEq : 9+2*t = (9+2*a)+128*u := by
      conv_lhs => rw [htEq]
      ring
    refine mem_biUnion.mpr ⟨a,mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
    refine mem_image.mpr ⟨u,?_,htEq.symm⟩
    rw [Erdos396OutputTails.moderateFailures,mem_filter]
    exact ⟨mem_range.mpr hu,hEq ▸ htWindow,p,hp,hCut hpCut,hEq ▸ hBad⟩
  have hCard (a) (ha : a ∈ range 64) : K*(F a).card ≤ 14978*M := by
    have hL : threshold a ≤ L := le_sup (f := threshold) ha
    have hThresholdM : threshold a ≤ M := Nat.le_of_mul_le_mul_left
      ((Nat.mul_le_mul_left 64 hL).trans (hLargeN.trans hM)) (by decide)
    exact (Nat.mul_le_mul_left _ card_image_le).trans (hThreshold a M hThresholdM)
  calc
    _ ≤ K*((range 64).biUnion F).card := Nat.mul_le_mul_left _ (card_le_card hCover)
    _ ≤ K*(∑ a ∈ range 64, (F a).card) := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ a ∈ range 64, K*(F a).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _a ∈ range 64, 14978*M := sum_le_sum hCard
    _ = 14978*(64*M) := by rw [sum_const,card_range,nsmul_eq_mul]; ring
    _ ≤ 14978*(N+63) := Nat.mul_le_mul_left _ hRounded

/-- Eventually fewer than 1% of odd parameters fail at primes with
`p^44 ≤ N`. Larger primes are outside the conclusion. -/
theorem quartic_odd_moderate_prime_one_percent :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 100 *
      (Erdos396OutputTails.moderateFailures (fun t => quarticEndpoint (9+2*t)) 18 N 44).card < N := by
  obtain ⟨N₀,hN₀⟩ := quartic_odd_moderate_prime_density (d := 43) (by decide)
  refine ⟨max N₀ 190,fun N hN => ?_⟩
  have hLarge : 190 ≤ N := (le_max_right _ _).trans hN
  have hBound := hN₀ N ((le_max_left _ _).trans hN)
  rw [show 2^((43-1)/2) = (2097152 : ℕ) by decide,
    show 43+1 = (44 : ℕ) by decide] at hBound
  omega

#print axioms quartic_odd_moderate_prime_density
#print axioms quartic_odd_moderate_prime_one_percent

end Erdos396PolynomialPrimeDensity
