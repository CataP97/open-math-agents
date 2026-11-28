import QuadraticDigitCovers
import InverseSquarePrimeTails

/-! Uniform moderate-prime failure counts for quadratic endpoint parameters. -/

namespace Erdos396QuadraticTails

open Finset Erdos396ModeratePrimeTails Erdos396QuadraticPrimeDensity

noncomputable def moderateFailures (f : ℕ → ℕ) (W N d : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter fun t => W ≤ f t ∧ ∃ p, p.Prime ∧ p^d ≤ N ∧
    (f t).centralBinom.factorization p < ((f t).descFactorial W).factorization p

theorem quadratic_moderate_prime_density {A B C W T d : ℕ}
    (hA : 0 < A) (hd : 2 ≤ d) (hD : 2496*W ≤ d)
    (hT : 2 ≤ T) (hSquareT : 24*d*W ≤ T)
    (hGood : ∀ p, p.Prime → T < p → GoodPrime A B C W p) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (2*d) * (moderateFailures (quadratic A B C) W N d).card ≤ N := by
  classical
  let P := (range (T+1)).filter Nat.Prime
  have hP : ∀ p ∈ P, Nat.Prime p := fun _ hp => (mem_filter.mp hp).2
  obtain ⟨N₀,hFixed⟩ := quadratic_finite_prime_failures_density_zero P hP A B C W (6*d) hA
  refine ⟨max N₀ 2,fun N hN => ?_⟩
  have hLargeN : 2 ≤ N := (le_max_right N₀ 2).trans hN
  let f := quadratic A B C
  let S := (range N).filter fun t => ∃ p ∈ P,
    (f t).centralBinom.factorization p < ((f t).descFactorial W).factorization p
  let F := screenedPrimeTail N T d (simpleFailures A B C W N)
  let Q := screenedPrimeTail N T d (squareDemands A B C W N)
  let M := moderateFailures f W N d
  have hSmall : (6*d)*S.card ≤ N := hFixed N ((le_max_left N₀ 2).trans hN)
  have hSimple : d^2 * F.card ≤ 416*N*W := by
    have hh := geometric_prime_tail (simpleFailures A B C W N) (w := 2*W)
      (fun p hp hp3 hpT _ hPwr => by
        have hb := simple_failure_geometric (hGood p hp hpT) hp3 hPwr
        exact hb.trans_eq (by ring))
      hLargeN hd hT
    change d^2 * F.card ≤ 208*N*(2*W) at hh
    exact hh.trans_eq (by ring)
  have hSquare : T*Q.card ≤ 4*N*W := by
    apply inverse_square_prime_tail _ (by omega)
    intro p hp
    obtain ⟨_,hP,hPT,hCut⟩ := mem_filter.mp hp
    exact square_demand_period_bound (hGood p hP hPT)
      ((Nat.pow_le_pow_right hP.pos hd).trans hCut)
  have hSimpleScaled : (6*d)*F.card ≤ N := by
    apply Nat.le_of_mul_le_mul_left (c := d) _ (by omega)
    calc
      d*((6*d)*F.card) = 6*(d^2*F.card) := by ring
      _ ≤ 6*(416*N*W) := Nat.mul_le_mul_left _ hSimple
      _ = (2496*W)*N := by ring
      _ ≤ d*N := Nat.mul_le_mul_right N hD
  have hSquareScaled : (6*d)*Q.card ≤ N := by
    apply Nat.le_of_mul_le_mul_left (c := T) _ (by omega)
    calc
      T*((6*d)*Q.card) = (6*d)*(T*Q.card) := by ring
      _ ≤ (6*d)*(4*N*W) := Nat.mul_le_mul_left _ hSquare
      _ = (24*d*W)*N := by ring
      _ ≤ T*N := Nat.mul_le_mul_right N hSquareT
  have hCover : M ⊆ S ∪ F ∪ Q := by
    intro t ht
    obtain ⟨htN,htW,p,hp,hCut,hBad⟩ := mem_filter.mp ht
    by_cases hpT : p ≤ T
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨htN,p,
        mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩,hBad⟩))
    · have hPN : p ≤ N := (le_self_pow₀ hp.one_lt.le (by omega : d ≠ 0)).trans hCut
      have hScreen : p ∈ screenedPrimes N T d :=
        mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hPN),hp,by omega,hCut⟩
      by_cases hLarge : 2 ≤ ((f t).descFactorial W).factorization p
      · exact mem_union_right _ (mem_biUnion.mpr ⟨p,hScreen,mem_filter.mpr ⟨htN,htW,hLarge⟩⟩)
      · have hd1 : ((f t).descFactorial W).factorization p = 1 := by omega
        have hs0 : (f t).centralBinom.factorization p = 0 := by omega
        exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
          ⟨p,hScreen,mem_filter.mpr ⟨htN,htW,hd1,hs0⟩⟩))
  have hCard : M.card ≤ S.card+F.card+Q.card := (card_le_card hCover).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hScale := Nat.mul_le_mul_left (6*d) hCard
  rw [Nat.mul_add,Nat.mul_add] at hScale
  have hTotal : (6*d)*M.card ≤ 3*N := by omega
  apply Nat.le_of_mul_le_mul_left (c := 3) _ (by decide)
  calc
    3*((2*d)*M.card) = (6*d)*M.card := by ring
    _ ≤ 3*N := hTotal

private def reflectedA : ℕ := 210*2310^2
private def reflectedB : ℕ := (420*673-13)*2310
private def reflectedC : ℕ := 95106342

theorem reflected_good_prime_of_large {p : ℕ} (hp : p.Prime) (hP : 14280 < p) :
    GoodPrime reflectedA reflectedB reflectedC 18 p := by
  let : Fact p.Prime := ⟨hp⟩
  have hNo₂₁₀ : ¬p ∣ 210 := fun h => (by omega : ¬p ≤ 210) (Nat.le_of_dvd (by decide) h)
  have hNo₂₃₁₀ : ¬p ∣ 2310 := fun h => (by omega : ¬p ≤ 2310) (Nat.le_of_dvd (by decide) h)
  have hLead : ¬p ∣ reflectedA := by
    intro hh
    rcases hp.dvd_mul.mp hh with h | h
    · exact hNo₂₁₀ h
    · exact hNo₂₃₁₀ (hp.dvd_of_dvd_pow h)
  have hNoZ : (2310 : ZMod p) ≠ 0 := hNo₂₃₁₀ ∘ (ZMod.natCast_eq_zero_iff 2310 p).mp
  refine ⟨hp,by omega,hLead,fun r hr => derivative_unit_mod_of_root ?_ hr⟩
  intro i hi hDisc
  have hDC : reflectedB^2+671*2310^2 = 4*reflectedA*reflectedC := by decide +kernel
  have hZDC := congrArg (fun x : ℕ => (x : ZMod p)) hDC
  push_cast at hZDC
  have hAZ : (reflectedA : ZMod p) = 210*(2310:ZMod p)^2 := by
    change ((210*2310^2 : ℕ) : ZMod p) = _
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hEq : (reflectedB : ZMod p)^2+4*reflectedA*i-4*reflectedA*reflectedC =
      (2310 : ZMod p)^2*(840*(i:ZMod p)-671) := by
    rw [← hZDC,hAZ]
    ring
  have hZero := sub_eq_zero.mpr hDisc
  rw [hEq] at hZero
  have hV : (((840*i:ℕ) : ZMod p)) = ((671:ℕ) : ZMod p) := by
    push_cast
    exact sub_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_left (pow_ne_zero _ hNoZ))
  have hI : 840*i < p := by omega
  have hVal := congrArg ZMod.val hV
  rw [ZMod.val_natCast_of_lt hI,ZMod.val_natCast_of_lt (by omega : 671 < p)] at hVal
  omega

/-- For the reflected quadratic family, primes up to N^(1/d) cause
failures for at most N/(2d) parameters once N is sufficiently large. -/
theorem reflected_moderate_prime_density {d : ℕ} (hd : 44928 ≤ d) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (2*d)*(moderateFailures reflectedEndpoint 18 N d).card ≤ N := by
  let T := 24*d*18+14281
  have hh := quadratic_moderate_prime_density
    (A := reflectedA) (B := reflectedB) (C := reflectedC) (W := 18) (T := T) (d := d)
    (by decide) (by omega) (by omega) (by dsimp [T]; omega) (by dsimp [T]; omega)
    (fun p hp hPT => reflected_good_prime_of_large hp (by dsimp [T] at hPT; omega))
  have he : reflectedEndpoint = quadratic reflectedA reflectedB reflectedC := funext reflected_endpoint_eq
  simpa only [he] using hh

#print axioms quadratic_moderate_prime_density
#print axioms reflected_good_prime_of_large
#print axioms reflected_moderate_prime_density

end Erdos396QuadraticTails
