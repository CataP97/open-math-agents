import SmallPrimeDensity

namespace Erdos396QuadraticPrimeDensity

open Finset Erdos396SmallPrimeDensity

/-- Recovering all but a fixed number of the input digits controls every
fiber over a prime-power modulus. -/
theorem periodic_fiber_of_modEq {p : ℕ} (hp : p.Prime) (f : ℕ → ℕ) (s : ℕ)
    (hPreserves : ∀ b {x y}, x ≡ y [MOD p^b] → f x ≡ f y [MOD p^b])
    (hRecovers : ∀ b {x y}, f x ≡ f y [MOD p^b] → x ≡ y [MOD p^(b-s)]) :
    PeriodicFiberBound p f (p^s) := by
  refine ⟨fun b t => hPreserves b (Nat.mod_modEq t _),?_⟩
  intro b R
  rw [← card_range (n := p^s),← card_product]
  let Q := p^(b-s)
  apply card_le_card_of_injOn (fun t : ℕ => (t/Q,f t % p^b))
  · intro t ht
    obtain ⟨htR,htV⟩ := mem_filter.mp ht
    have hTop : p^b ≤ p^s * Q := by
      dsimp [Q]
      rw [← pow_add]
      exact Nat.pow_le_pow_right hp.pos (by omega)
    have hQuot : t/Q < p^s := (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr
      ((mem_range.mp htR).trans_le hTop)
    exact mem_product.mpr ⟨mem_range.mpr hQuot,htV⟩
  · intro x _ y _ h
    obtain ⟨hDiv,hMod⟩ := Prod.mk.inj h
    exact (Nat.modEq_iff_eq_of_div_eq hDiv).mp (hRecovers b hMod)

/-- A natural quadratic with a scale and an offset. -/
def scaledQuadratic (m A B C t : ℕ) : ℕ :=
  C + m * (A*t^2+B*t)

private theorem scaled_quadratic_respects (m A B C : ℕ) {n x y : ℕ}
    (h : x ≡ y [MOD n]) : scaledQuadratic m A B C x ≡ scaledQuadratic m A B C y [MOD n] :=
  ((((h.pow 2).mul_left A).add (h.mul_left B)).mul_left m).add_left C

private theorem scaled_quadratic_add (m A B C x d : ℕ) :
    scaledQuadratic m A B C (x+d) =
      scaledQuadratic m A B C x + m * (d * (A*(2*x+d)+B)) := by
  unfold scaledQuadratic
  ring

private theorem scaled_quadratic_recovers {p : ℕ} (hp : p.Prime) (s A B C b : ℕ)
    (hA : p ∣ A) (hB : ¬ p ∣ B) {x y : ℕ}
    (h : scaledQuadratic (p^s) A B C x ≡ scaledQuadratic (p^s) A B C y [MOD p^b]) :
    x ≡ y [MOD p^(b-s)] := by
  wlog hxy : x ≤ y generalizing x y
  · exact (this h.symm (by omega)).symm
  by_cases hs : s ≤ b
  · have hy : y = x+(y-x) := by omega
    have he : scaledQuadratic (p^s) A B C y =
        scaledQuadratic (p^s) A B C x + p^s * ((y-x) * (A*(2*x+(y-x))+B)) := by
      conv_lhs => rw [hy]
      exact scaled_quadratic_add _ _ _ _ _ _
    have hdiff : p^b ∣ p^s * ((y-x) * (A*(2*x+(y-x))+B)) := by
      have hd := Nat.ModEq.dvd' h
      rwa [he,Nat.add_sub_cancel_left] at hd
    have hPow : p^b = p^s * p^(b-s) := by rw [← pow_add,Nat.add_sub_of_le hs]
    rw [hPow] at hdiff
    have hProd : p^(b-s) ∣ (y-x) * (A*(2*x+(y-x))+B) :=
      Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos s) hdiff
    have hAdiv : p ∣ A*(2*x+(y-x)) := dvd_mul_of_dvd_left hA _
    have hUnit : ¬ p ∣ A*(2*x+(y-x))+B :=
      fun h => hB ((Nat.dvd_add_iff_right hAdiv).mpr h)
    exact Nat.modEq_of_dvd' hxy
      ((hp.coprime_pow_of_not_dvd hUnit).symm.dvd_of_dvd_mul_right hProd)
  · rw [Nat.sub_eq_zero_of_le (by omega : b ≤ s),pow_zero]
    simp [Nat.ModEq,Nat.mod_one]

/-- If the quadratic coefficient is divisible by the prime while the
linear coefficient is a unit, the scaled sequence has at most p^s
parameter residues above each endpoint residue. -/
theorem scaled_quadratic_periodic_fibers {p : ℕ} (hp : p.Prime) (s A B C : ℕ)
    (hA : p ∣ A) (hB : ¬ p ∣ B) :
    PeriodicFiberBound p (scaledQuadratic (p^s) A B C) (p^s) := by
  apply periodic_fiber_of_modEq hp _ s
  · intro b x y h
    exact scaled_quadratic_respects _ _ _ _ h
  · intro b x y h
    exact scaled_quadratic_recovers hp s A B C b hA hB h

theorem scaled_quadratic_failures_density_zero {p : ℕ} (hp : p.Prime) (s A B C W L : ℕ)
    (hA : p ∣ A) (hB : ¬ p ∣ B) :
    ∃ T : ℕ, ∀ N ≥ T, L * ((range N).filter fun t =>
      (scaledQuadratic (p^s) A B C t).centralBinom.factorization p <
        ((scaledQuadratic (p^s) A B C t).descFactorial W).factorization p).card ≤ N :=
  eventually_fixed_prime_along hp (scaled_quadratic_periodic_fibers hp s A B C hA hB) W L

#print axioms scaled_quadratic_failures_density_zero


/-- A small exceptional set of residues and relative density estimates
within each other residue class together give an ambient estimate. -/
theorem eventually_sparse_of_residue_classes (Bad : ℕ → Prop) [DecidablePred Bad]
    {M L : ℕ} (hM : 0 < M) (R : Finset ℕ) (hR : 4*L*R.card ≤ M)
    (hClass : ∀ r ∈ (range M) \ R, ∃ T : ℕ, ∀ N ≥ T,
      (4*L) * ((range N).filter fun q => Bad (r+M*q)).card ≤ N) :
    ∃ T : ℕ, ∀ N ≥ T, L * ((range N).filter Bad).card ≤ N := by
  classical
  let S := (range M) \ R
  choose cut hCut using hClass
  let T := S.sup (fun r => if hr : r ∈ S then cut r hr else 0)
  refine ⟨M*(T+1),fun N hN => ?_⟩
  have hNM : M ≤ N := (Nat.le_mul_of_pos_right M (Nat.succ_pos T)).trans hN
  have hT : T ≤ N/M := (Nat.le_div_iff_mul_le hM).mpr (by
    rw [Nat.mul_comm T M]
    exact (Nat.mul_le_mul_left M (Nat.le_succ _)).trans hN)
  let F := (range N).filter Bad
  let G := (range N).filter fun t => Bad t ∧ t % M ∈ S
  let D := (range N).filter fun t => t % M ∈ R
  let E (r : ℕ) := (range (N/M+1)).filter fun q => Bad (r+M*q)
  have hGD : F ⊆ G ∪ D := by
    intro t ht
    obtain ⟨htR,htB⟩ := mem_filter.mp ht
    by_cases hr : t%M ∈ R
    · exact mem_union_right _ (mem_filter.mpr ⟨htR,hr⟩)
    · exact mem_union_left _ (mem_filter.mpr
        ⟨htR,htB,mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ hM),hr⟩⟩)
  have hGsum : G.card ≤ ∑ r ∈ S, (E r).card := by
    rw [← card_sigma]
    apply card_le_card_of_injOn (fun t : ℕ => ⟨t%M,t/M⟩)
    · intro t ht
      obtain ⟨htR,htB,htS⟩ := mem_filter.mp ht
      have htQ : t / M < N / M + 1 :=
        Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp htR).le)
      exact mem_sigma.mpr ⟨htS,mem_filter.mpr ⟨mem_range.mpr htQ,by
        rwa [add_comm,Nat.div_add_mod]⟩⟩
    · intro a _ b _ he
      have he1 : a % M = b % M := congrArg (fun z : Sigma (fun _ : ℕ => ℕ) => z.1) he
      have he2 : a / M = b / M := congrArg (fun z : Sigma (fun _ : ℕ => ℕ) => z.2) he
      rw [← Nat.div_add_mod a M,← Nat.div_add_mod b M,he1,he2]
  have hEach (r : ℕ) (hr : r ∈ S) : (4*L)*(E r).card ≤ N/M+1 := by
    have hc : cut r hr ≤ T := by
      simpa [hr,T] using
        (Finset.le_sup (s := S) (f := fun r => if hr : r ∈ S then cut r hr else 0) hr)
    exact hCut r hr _ (hc.trans (hT.trans (Nat.le_succ _)))
  have hUpper : M * (N/M+1) ≤ 2*N := by
    rw [Nat.mul_add, mul_one, Nat.mul_comm M (N/M)]
    have h := Nat.div_mul_le_self N M
    omega
  have hGood : (4*L)*G.card ≤ 2*N := calc
    _ ≤ (4*L)*∑ r ∈ S, (E r).card := Nat.mul_le_mul_left _ hGsum
    _ = ∑ r ∈ S, (4*L)*(E r).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _r ∈ S, (N/M+1) := sum_le_sum hEach
    _ = S.card*(N/M+1) := by simp [Nat.mul_comm]
    _ ≤ M*(N/M+1) := Nat.mul_le_mul_right _ (by
      rw [← card_range (n:=M)]
      exact card_le_card sdiff_subset)
    _ ≤ _ := hUpper
  have hG : 2*L*G.card ≤ N := by
    have h : 2*(2*L*G.card) = 4*L*G.card := by ring
    rw [← h] at hGood
    omega
  have hD : 2*L*D.card ≤ N := scaled_card_periodic_le R hNM (calc
    _ = 4*L*R.card := by ring
    _ ≤ _ := hR)
  have hUnion := Nat.mul_le_mul_left (2*L) ((card_le_card hGD).trans (card_union_le _ _))
  rw [Nat.mul_add,Nat.mul_assoc] at hUnion
  change L*F.card ≤ N
  omega

/-- The natural quadratic (A t^2+B t+C). -/
def quadratic (A B C t : ℕ) : ℕ := scaledQuadratic 1 A B C t

private theorem quadratic_good_class {p : ℕ} (hp : p.Prime) (A B C k r : ℕ)
    (hGood : ¬ p^k ∣ 2*A*r+B) :
    ∃ s a b : ℕ, p ∣ a ∧ ¬ p ∣ b ∧
      (fun t => quadratic A B C (r+p^k*t)) =
        scaledQuadratic (p^s) a b (quadratic A B C r) := by
  have hNonzero : 2*A*r+B ≠ 0 := fun h => hGood (h ▸ dvd_zero _)
  obtain ⟨e,b,hUnit,hDer⟩ := Nat.exists_eq_pow_mul_and_not_dvd hNonzero p hp.ne_one
  have he : e < k := by
    by_contra! hh
    apply hGood
    rw [hDer]
    exact (pow_dvd_pow p hh).trans (dvd_mul_right _ _)
  let a := A * p^(k-e)
  refine ⟨k+e,a,b,dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) A,hUnit,?_⟩
  funext t
  have hQuad : p^(k+e)*a = A*(p^k)^2 := by
    calc
      _ = A * p^(k+e+(k-e)) := by unfold a; rw [pow_add _ (k+e)]; ring
      _ = _ := by rw [show k+e+(k-e)=k+k by omega,pow_add,pow_two]
  have hLin : p^(k+e)*b = p^k*(2*A*r+B) := by rw [hDer,pow_add,mul_assoc]
  calc
    quadratic A B C (r+p^k*t) =
      quadratic A B C r + (A*(p^k)^2)*t^2 + (p^k*(2*A*r+B))*t := by
        unfold quadratic scaledQuadratic
        ring
    _ = scaledQuadratic (p^(k+e)) a b (quadratic A B C r) t := by
        rw [← hQuad,← hLin]
        unfold scaledQuadratic
        ring

/-- For every fixed prime, failed carry comparisons have relative
density zero along any natural quadratic of positive leading coefficient. -/
theorem quadratic_fixed_prime_failures_density_zero {p : ℕ} (hp : p.Prime)
    (A B C W L : ℕ) (hA : 0 < A) :
    ∃ T : ℕ, ∀ N ≥ T, L * ((range N).filter fun t =>
      (quadratic A B C t).centralBinom.factorization p <
        ((quadratic A B C t).descFactorial W).factorization p).card ≤ N := by
  obtain ⟨d,b,hb,hSlope⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show (2*A : ℕ) ≠ 0 by omega) p hp.ne_one
  let k := (4*L+1)+d
  let M := p^k
  let R := (range M).filter fun r => M ∣ 2*A*r+B
  have hResidue : residuePreimage p (scaledQuadratic (p^d) 0 b B) k {0} = R := by
    ext r
    simp only [residuePreimage,R,M,mem_filter,mem_singleton,Nat.dvd_iff_mod_eq_zero]
    rw [hSlope]
    simp [scaledQuadratic,Nat.mul_assoc,Nat.add_comm]
  have hCard : R.card ≤ p^d := by
    have h := (scaled_quadratic_periodic_fibers hp d 0 b B (dvd_zero p) hb).card k {0}
    simpa only [hResidue,card_singleton,mul_one] using h
  have hPower : 4*L ≤ p^(4*L+1) :=
    (Nat.le_succ _).trans ((show 4*L+1 < 2^(4*L+1) from Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_left hp.two_le _))
  have hSmall : 4*L*R.card ≤ M := calc
    _ ≤ 4*L*p^d := Nat.mul_le_mul_left _ hCard
    _ ≤ p^(4*L+1)*p^d := Nat.mul_le_mul_right _ hPower
    _ = M := (pow_add p (4*L+1) d).symm
  refine eventually_sparse_of_residue_classes
    (fun t => (quadratic A B C t).centralBinom.factorization p <
      ((quadratic A B C t).descFactorial W).factorization p) (pow_pos hp.pos _) R hSmall ?_
  intro r hr
  have hNot : ¬ p^k ∣ 2*A*r+B := fun h =>
    (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨(mem_sdiff.mp hr).1,h⟩)
  obtain ⟨s,a,b,ha,hb,hF⟩ := quadratic_good_class hp A B C k r hNot
  have hF' (t : ℕ) : quadratic A B C (r+p^k*t) =
      scaledQuadratic (p^s) a b (quadratic A B C r) t := congrFun hF t
  simp_rw [hF']
  exact scaled_quadratic_failures_density_zero hp s a b (quadratic A B C r) W (4*L) ha hb

/-- The same relative density statement for any fixed finite set of primes. -/
theorem quadratic_finite_prime_failures_density_zero (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (A B C W L : ℕ) (hA : 0 < A) :
    ∃ T : ℕ, ∀ N ≥ T, L * ((range N).filter fun t => ∃ p ∈ P,
      (quadratic A B C t).centralBinom.factorization p <
        ((quadratic A B C t).descFactorial W).factorization p).card ≤ N :=
  finite_prime_failures_density_zero_of_each P (quadratic A B C) W L fun p hp =>
    quadratic_fixed_prime_failures_density_zero (hP p hp) A B C W (L * P.card) hA

#print axioms quadratic_fixed_prime_failures_density_zero
#print axioms quadratic_finite_prime_failures_density_zero


/-- Restricting the parameter to a fixed arithmetic progression preserves
the density-zero conclusion. -/
theorem quadratic_progression_failures_density_zero (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (A B C r m W L : ℕ) (hA : 0 < A) (hm : 0 < m) :
    ∃ T : ℕ, ∀ N ≥ T, L * ((range N).filter fun t => ∃ p ∈ P,
      (quadratic A B C (r+m*t)).centralBinom.factorization p <
        ((quadratic A B C (r+m*t)).descFactorial W).factorization p).card ≤ N := by
  have hEq (t : ℕ) : quadratic A B C (r+m*t) =
      quadratic (A*m^2) ((2*A*r+B)*m) (quadratic A B C r) t := by
    unfold quadratic scaledQuadratic
    ring
  simp_rw [hEq]
  exact quadratic_finite_prime_failures_density_zero P hP _ _ _ W L
    (Nat.mul_pos hA (pow_pos hm _))

/-- The reflected quadratic family on the parameter progression t ≡ 673 (mod 2310). -/
def reflectedEndpoint (t : ℕ) : ℕ :=
  210*(673+2310*t)^2 - 13*(673+2310*t) + 1

theorem reflected_endpoint_eq (t : ℕ) :
    reflectedEndpoint t = quadratic (210*2310^2) ((420*673-13)*2310) 95106342 t := by
  let u := 673+2310*t
  have hPos : 1 ≤ u := by dsimp [u]; omega
  have hMono : 13*u ≤ 210*u^2 := calc
    _ ≤ (210*u)*u := Nat.mul_le_mul_right u (by omega)
    _ = _ := by ring
  have hExpand : 210*u^2 + 1 =
      quadratic (210*2310^2) ((420*673-13)*2310) 95106342 t + 13*u := by
    unfold u quadratic scaledQuadratic
    norm_num
    ring
  change 210*u^2-13*u+1 = _
  omega

theorem reflected_fixed_prime_failures_density_zero (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (W L : ℕ) :
    ∃ T : ℕ, ∀ N ≥ T, L * ((range N).filter fun t => ∃ p ∈ P,
      (reflectedEndpoint t).centralBinom.factorization p <
        ((reflectedEndpoint t).descFactorial W).factorization p).card ≤ N := by
  simp_rw [reflected_endpoint_eq]
  exact quadratic_finite_prime_failures_density_zero P hP _ _ _ W L (by decide)

/-- All valuation comparisons requested above the given cutoff. -/
def passesLargePrimes (cutoff W n : ℕ) : Prop :=
  W ≤ n ∧ ∀ p ∈ (n.descFactorial W).primeFactors, cutoff < p →
    (n.descFactorial W).factorization p ≤ n.centralBinom.factorization p

instance (cutoff W n : ℕ) : Decidable (passesLargePrimes cutoff W n) := by
  unfold passesLargePrimes
  infer_instance

/-- Positive upper density for the remaining large-prime tests within a
quadratic family would give a full divisibility witness in that family. -/
theorem large_prime_density_suffices_for_quadratic
    (A B C W cutoff : ℕ) (hA : 0 < A)
    (hLarge : ∃ c : ℕ, 0 < c ∧ ∀ T : ℕ, ∃ N ≥ T, N ≤
      c * ((range N).filter fun t => passesLargePrimes cutoff W (quadratic A B C t)).card) :
    ∃ t, W ≤ quadratic A B C t ∧
      (quadratic A B C t).descFactorial W ∣ (quadratic A B C t).centralBinom := by
  obtain ⟨c,_,hFreq⟩ := hLarge
  let P := (range (cutoff+1)).filter Nat.Prime
  obtain ⟨T,hSparse⟩ := quadratic_finite_prime_failures_density_zero P
    (fun p hp => (mem_filter.mp hp).2) A B C W (2*c) hA
  obtain ⟨N,hN,hFreqN⟩ := hFreq (max T 1)
  let G := (range N).filter fun t => passesLargePrimes cutoff W (quadratic A B C t)
  let S := (range N).filter fun t => ∃ p ∈ P,
    (quadratic A B C t).centralBinom.factorization p <
      ((quadratic A B C t).descFactorial W).factorization p
  have hSmall : (2*c)*S.card ≤ N := hSparse N (le_trans (le_max_left _ _) hN)
  have hPos : 0 < N := by omega
  have hSize : S.card < G.card := by
    by_contra! h
    have hCount : N ≤ c*S.card := hFreqN.trans (Nat.mul_le_mul_left c h)
    rw [Nat.mul_assoc] at hSmall
    omega
  obtain ⟨t,ht,hExc⟩ := exists_mem_notMem_of_card_lt_card hSize
  obtain ⟨htR,htW,htLarge⟩ := mem_filter.mp ht
  refine ⟨t,htW,?_⟩
  apply (Nat.factorization_le_iff_dvd
    (Nat.descFactorial_pos.mpr htW).ne' (Nat.centralBinom_ne_zero _)).mp
  rw [Finsupp.le_def]
  intro p
  by_cases hp : p ∈ ((quadratic A B C t).descFactorial W).primeFactors
  · by_cases hc : cutoff < p
    · exact htLarge p hp hc
    · by_contra! h
      exact hExc (mem_filter.mpr ⟨htR,p,
        mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_of_mem_primeFactors hp⟩,h⟩)
  · have hv : ((quadratic A B C t).descFactorial W).factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hp)
    simp [hv]

#print axioms quadratic_progression_failures_density_zero
#print axioms reflected_fixed_prime_failures_density_zero
#print axioms large_prime_density_suffices_for_quadratic

end Erdos396QuadraticPrimeDensity
