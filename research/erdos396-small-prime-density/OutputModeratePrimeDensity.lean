import OutputDigitCovers
import InverseSquarePrimeTails

/-! Uniform moderate-prime failure counts for endpoint maps with simple residue fibers. -/

namespace Erdos396OutputTails

open Finset Erdos396ModeratePrimeTails

noncomputable def moderateFailures (f : ℕ → ℕ) (W N d : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter fun t => W ≤ f t ∧ ∃ p, p.Prime ∧ p^d ≤ N ∧
    (f t).centralBinom.factorization p < ((f t).descFactorial W).factorization p

def fixedPrimeFailures (f : ℕ → ℕ) (W N : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (range N).filter fun t => ∃ p ∈ P,
    (f t).centralBinom.factorization p < ((f t).descFactorial W).factorization p

private theorem moderate_failures_card_le_sum (f : ℕ → ℕ) (W N T d : ℕ) (hd : 0 < d) :
    (moderateFailures f W N d).card ≤
      (fixedPrimeFailures f W N ((range (T+1)).filter Nat.Prime)).card +
      (screenedPrimeTail N T d (simpleFailures f W N)).card +
      (screenedPrimeTail N T d (squareDemands f W N)).card := by
  classical
  let S := fixedPrimeFailures f W N ((range (T+1)).filter Nat.Prime)
  let F := screenedPrimeTail N T d (simpleFailures f W N)
  let Q := screenedPrimeTail N T d (squareDemands f W N)
  let M := moderateFailures f W N d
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
  exact (card_le_card hCover).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))

private theorem square_demand_prime_tail {f : ℕ → ℕ} {W D N T d : ℕ}
    (hd : 2 ≤ d) (hT : 0 < T)
    (hGood : ∀ p, p.Prime → T < p → GoodPrime f W D p) :
    T*(screenedPrimeTail N T d (squareDemands f W N)).card ≤ 2*N*(D*W) := by
  apply inverse_square_prime_tail _ hT
  intro p hp
  obtain ⟨_,hP,hPT,hCut⟩ := mem_filter.mp hp
  exact square_demand_period_bound (hGood p hP hPT)
    ((Nat.pow_le_pow_right hP.pos hd).trans hCut)

/-- A fixed-prime estimate and uniform simple fibers give a bound for
the union of failures over primes with `p^d ≤ N`. -/
theorem moderate_prime_density {f : ℕ → ℕ} {W D T d : ℕ}
    (hd : 2 ≤ d) (hD : 1248*(D*W) ≤ d)
    (hT : 2 ≤ T) (hSquareT : 12*d*(D*W) ≤ T)
    (hGood : ∀ p, p.Prime → T < p → GoodPrime f W D p)
    (hFixed : ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (6*d) * (fixedPrimeFailures f W N ((range (T+1)).filter Nat.Prime)).card ≤ N) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (2*d) * (moderateFailures f W N d).card ≤ N := by
  classical
  let P := (range (T+1)).filter Nat.Prime
  obtain ⟨N₀,hFixed⟩ := hFixed
  refine ⟨max N₀ 2,fun N hN => ?_⟩
  have hLargeN : 2 ≤ N := (le_max_right N₀ 2).trans hN
  let S := fixedPrimeFailures f W N P
  let F := screenedPrimeTail N T d (simpleFailures f W N)
  let Q := screenedPrimeTail N T d (squareDemands f W N)
  let M := moderateFailures f W N d
  have hSmall : (6*d)*S.card ≤ N := hFixed N ((le_max_left N₀ 2).trans hN)
  have hSimple : d^2 * F.card ≤ 208*N*(D*W) :=
    geometric_prime_tail (simpleFailures f W N)
      (fun p hp hp3 hpT _ hPwr => simple_failure_geometric (hGood p hp hpT) hp3 hPwr)
      hLargeN hd hT
  have hSquare : T*Q.card ≤ 2*N*(D*W) := square_demand_prime_tail hd (by omega) hGood
  have hSimpleScaled : (6*d)*F.card ≤ N := by
    apply Nat.le_of_mul_le_mul_left (c := d) _ (by omega)
    calc
      d*((6*d)*F.card) = 6*(d^2*F.card) := by ring
      _ ≤ 6*(208*N*(D*W)) := Nat.mul_le_mul_left _ hSimple
      _ = (1248*(D*W))*N := by ring
      _ ≤ d*N := Nat.mul_le_mul_right N hD
  have hSquareScaled : (6*d)*Q.card ≤ N := by
    apply Nat.le_of_mul_le_mul_left (c := T) _ (by omega)
    calc
      T*((6*d)*Q.card) = (6*d)*(T*Q.card) := by ring
      _ ≤ (6*d)*(2*N*(D*W)) := Nat.mul_le_mul_left _ hSquare
      _ = (12*d*(D*W))*N := by ring
      _ ≤ T*N := Nat.mul_le_mul_right N hSquareT
  have hCard : M.card ≤ S.card+F.card+Q.card :=
    moderate_failures_card_le_sum f W N T d (by omega)
  have hScale := Nat.mul_le_mul_left (6*d) hCard
  rw [Nat.mul_add,Nat.mul_add] at hScale
  have hTotal : (6*d)*M.card ≤ 3*N := by omega
  apply Nat.le_of_mul_le_mul_left (c := 3) _ (by decide)
  calc
    3*((2*d)*M.card) = (6*d)*M.card := by ring
    _ ≤ 3*N := hTotal

/-- Keeping the geometric decay yields an exponentially small rejected fraction
as the cutoff exponent grows. The initial sample threshold may depend on `k`. -/
theorem moderate_prime_density_weighted {f : ℕ → ℕ} {W D T d k : ℕ}
    (hd : 2 ≤ d) (hk : 2*k+1 ≤ d) (hT : 2 ≤ T) (hSquareT : 2^k*(2*(D*W)) ≤ T)
    (hGood : ∀ p, p.Prime → T < p → GoodPrime f W D p)
    (hFixed : ∃ N₀ : ℕ, ∀ N ≥ N₀,
      2^k * (fixedPrimeFailures f W N ((range (T+1)).filter Nat.Prime)).card ≤ N) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2^k * (moderateFailures f W N d).card ≤ (208*(D*W)+2)*N := by
  obtain ⟨N₀,hFixed⟩ := hFixed
  refine ⟨max N₀ 2,fun N hN => ?_⟩
  let S := fixedPrimeFailures f W N ((range (T+1)).filter Nat.Prime)
  let F := screenedPrimeTail N T d (simpleFailures f W N)
  let Q := screenedPrimeTail N T d (squareDemands f W N)
  let M := moderateFailures f W N d
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hSmall : 2^k*S.card ≤ N := hFixed N ((le_max_left _ _).trans hN)
  have hSimple : 2^k*F.card ≤ 208*N*(D*W) := by
    have hh := geometric_prime_tail_weighted (simpleFailures f W N)
      (fun p hp hp3 hpT _ hPwr => simple_failure_geometric (hGood p hp hpT) hp3 hPwr)
      hN2 hd hT hk
    refine Nat.le_of_mul_le_mul_left (c := d^2) ?_ (pow_pos (by omega) _)
    calc
      _ ≤ 208*N*(D*W)*(2*k+1)^2 := hh
      _ ≤ 208*N*(D*W)*d^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk 2)
      _ = _ := by ring
  have hSquare : 2^k*Q.card ≤ N := by
    have hh : T*Q.card ≤ 2*N*(D*W) := square_demand_prime_tail hd (by omega) hGood
    refine Nat.le_of_mul_le_mul_left (c := T) ?_ (by omega)
    calc
      _ = 2^k*(T*Q.card) := by ring
      _ ≤ 2^k*(2*N*(D*W)) := Nat.mul_le_mul_left _ hh
      _ = (2^k*(2*(D*W)))*N := by ring
      _ ≤ T*N := Nat.mul_le_mul_right _ hSquareT
  have hSum : M.card ≤ S.card+F.card+Q.card := moderate_failures_card_le_sum f W N T d (by omega)
  calc
    _ ≤ 2^k*(S.card+F.card+Q.card) := Nat.mul_le_mul_left _ hSum
    _ = 2^k*S.card + 2^k*F.card + 2^k*Q.card := by ring
    _ ≤ N + 208*N*(D*W) + N := by omega
    _ = _ := by ring

#print axioms moderate_prime_density_weighted
#print axioms moderate_prime_density

end Erdos396OutputTails
