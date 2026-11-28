import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3
import ModeratePrimeTails

/-! The moving-cutoff one-carry condition is equivalent to positive
upper density of full eighteen-term witnesses. -/

namespace Erdos396CompatibilityDensity

open Finset
open scoped Classical
open OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3

/-- Endpoints where the full window divides the central binomial coefficient. -/
noncomputable def fullWitnesses (N : ℕ) : Finset ℕ :=
  (range N).filter (fun n => 18 ≤ n ∧ n.descFactorial 18 ∣ n.centralBinom)

/-- Endpoints supplying at least one copy of each demanded prime above the cutoff. -/
noncomputable def radicalWitnesses (d N : ℕ) : Finset ℕ :=
  (range N).filter (fun n => 18 ≤ n ∧
    ∀ p : ℕ, p.Prime → N < p^d → p ∣ n.descFactorial 18 → p ∣ n.centralBinom)

noncomputable def smallFailures (d N : ℕ) : Finset ℕ :=
  (range N).filter (fun n => 18 ≤ n ∧
    ∃ p : ℕ, p.Prime ∧ p^d ≤ N ∧
      n.centralBinom.factorization p < (n.descFactorial 18).factorization p)

theorem full_subset_radical (d N : ℕ) : fullWitnesses N ⊆ radicalWitnesses d N := by
  intro n hn
  obtain ⟨hRange,hWindow,hDivides⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hRange,hWindow,fun _ _ _ hPrimeDivides => hPrimeDivides.trans hDivides⟩

/-- The excess cardinality of radical witnesses above the full set is bounded
by the below-cutoff valuation failures and one square-sieve budget. -/
theorem moving_cutoff_count_bound {d r N : ℕ} (hd : 0 < d) (hr : 0 < r)
    (hCut : (36*d*r)^d ≤ N)
    (hSmall : (2*d)*(smallFailures d N).card ≤ N) :
    (2*d*r)*(radicalWitnesses d N).card ≤
      (2*d*r)*(fullWitnesses N).card+(r+1)*N := by
  let T := 36*d*r
  have hdTimesR := Nat.mul_pos hd hr
  have hTlarge : 18 < T := by
    dsimp [T]
    rw [Nat.mul_assoc]
    omega
  obtain ⟨E,hSizeE,hInE⟩ := square_cover N T 18 (by omega)
  have hCover : radicalWitnesses d N ⊆ (fullWitnesses N ∪ smallFailures d N) ∪ E := by
    intro n hn
    obtain ⟨hRange,hWindow,hLarge⟩ := mem_filter.mp hn
    by_cases hFull : n.descFactorial 18 ∣ n.centralBinom
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hRange,hWindow,hFull⟩))
    have hWindowNe : n.descFactorial 18 ≠ 0 := (Nat.descFactorial_pos.mpr hWindow).ne'
    have hBinomNe : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
    have hFailure : ∃ p, n.centralBinom.factorization p < (n.descFactorial 18).factorization p := by
      by_contra! hAll
      exact hFull ((Nat.factorization_le_iff_dvd hWindowNe hBinomNe).mp hAll)
    obtain ⟨p,hFailure⟩ := hFailure
    have hDemand : 0 < (n.descFactorial 18).factorization p := by omega
    have hp : p.Prime := by
      by_contra hp
      exact hDemand.ne' (Nat.factorization_eq_zero_of_not_prime _ hp)
    by_cases hBelow : p^d ≤ N
    · exact mem_union_left _
        (mem_union_right _ (mem_filter.mpr ⟨hRange,hWindow,p,hp,hBelow,hFailure⟩))
    have hAboveT : T < p := by
      by_contra! hLe
      exact hBelow ((Nat.pow_le_pow_left hLe d).trans hCut)
    have hSupply : 0 < n.centralBinom.factorization p :=
      hp.factorization_pos_of_dvd hBinomNe (hLarge p hp (by omega) (Nat.dvd_of_factorization_pos hDemand.ne'))
    have hSquare : p^2 ∣ n.descFactorial 18 :=
      (hp.pow_dvd_iff_le_factorization hWindowNe).mpr (by omega)
    obtain ⟨i,hi,hDiv⟩ := square_offset hp 18 hWindow (hTlarge.trans hAboveT) hSquare
    exact mem_union_right _ (hInE n (mem_range.mp hRange) hWindow i hi p hAboveT hDiv)
  have hCount : (radicalWitnesses d N).card ≤
      (fullWitnesses N).card+(smallFailures d N).card+E.card :=
    (card_le_card hCover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have hSmallBudget : (2*d*r)*(smallFailures d N).card ≤ r*N := calc
    _ = r*((2*d)*(smallFailures d N).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left r hSmall
  have hSquareBudget : (2*d*r)*E.card ≤ N := calc
    _ ≤ (2*d*r)*(18*(N/T)) := Nat.mul_le_mul_left _ hSizeE
    _ = (N/T)*T := by dsimp [T]; ring
    _ ≤ _ := Nat.div_mul_le_self N T
  calc
    _ ≤ (2*d*r)*((fullWitnesses N).card+(smallFailures d N).card+E.card) :=
      Nat.mul_le_mul_left _ hCount
    _ = (2*d*r)*(fullWitnesses N).card+(2*d*r)*(smallFailures d N).card+(2*d*r)*E.card := by
      simp only [Nat.mul_add]
    _ ≤ _ := by rw [Nat.add_mul,one_mul]; omega

theorem moving_cutoff_approximation (r : ℕ) (hr : 0 < r) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ L : ℕ, ∀ N ≥ L,
      (fullWitnesses N).card ≤ (radicalWitnesses d N).card ∧
        (2*d*r)*(radicalWitnesses d N).card ≤
          (2*d*r)*(fullWitnesses N).card+(r+1)*N := by
  obtain ⟨d₀,hSmall⟩ := Erdos396ModeratePrimeTails.moderate_failures_density 18
  refine ⟨max d₀ 1,?_⟩
  intro d hd
  obtain ⟨L,hL⟩ := hSmall d ((le_max_left _ _).trans hd)
  refine ⟨max L ((36*d*r)^d),?_⟩
  intro N hN
  exact ⟨card_le_card (full_subset_radical d N),
    moving_cutoff_count_bound ((le_max_right _ _).trans hd) hr
      ((le_max_right _ _).trans hN) (hL N ((le_max_left _ _).trans hN))⟩

/-- There is a fixed positive fraction realized for arbitrarily large cutoffs. -/
def PositiveUpperWitnessDensity : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ L : ℕ, ∃ N ≥ L, N < C*(fullWitnesses N).card

theorem radical_density_at_every_larger_cutoff
    {C : ℕ} (hFull : ∀ L : ℕ, ∃ N ≥ L, N < C*(fullWitnesses N).card)
    {d : ℕ} (hd : C ≤ d) :
    ∀ L : ℕ, ∃ N ≥ L, N < d*(radicalWitnesses d N).card := by
  intro L
  obtain ⟨N,hN,hCount⟩ := hFull L
  exact ⟨N,hN,hCount.trans_le (Nat.mul_le_mul hd (card_le_card (full_subset_radical d N)))⟩

theorem moving_cutoff_equivalence_of_H1 (hSmall : H1) :
    H2 ↔ PositiveUpperWitnessDensity := by
  change
    (∀ d₀ : ℕ, ∃ d ≥ d₀, ∀ L : ℕ, ∃ N ≥ L, N < d*(radicalWitnesses d N).card) ↔
      PositiveUpperWitnessDensity
  constructor
  · intro hLarge
    obtain ⟨d₀,hThin⟩ := hSmall
    obtain ⟨d,hd,hDense⟩ := hLarge (max d₀ 1)
    have hd₀ : d₀ ≤ d := (le_max_left _ _).trans hd
    have hdPos : 0 < d := (le_max_right _ _).trans hd
    obtain ⟨L₀,hL₀⟩ := hThin d hd₀
    refine ⟨2*d*2,Nat.mul_pos (Nat.mul_pos (by decide) hdPos) (by decide),?_⟩
    intro L
    obtain ⟨N,hN,hMany⟩ := hDense (max L (max L₀ ((36*d*2)^d)))
    have hNL : L ≤ N := (le_max_left _ _).trans hN
    have hRest : max L₀ ((36*d*2)^d) ≤ N := (le_max_right _ _).trans hN
    have hEstimate := moving_cutoff_count_bound (d := d) (r := 2) hdPos (by decide)
      ((le_max_right _ _).trans hRest) (hL₀ N ((le_max_left _ _).trans hRest))
    have hMany' : 4*N < (2*d*2)*(radicalWitnesses d N).card := calc
      _ < 4*(d*(radicalWitnesses d N).card) := Nat.mul_lt_mul_of_pos_left hMany (by decide)
      _ = _ := by ring
    exact ⟨N,hNL,by omega⟩
  · intro hFull d₀
    obtain ⟨C,_,hC⟩ := hFull
    exact ⟨max d₀ C,le_max_left _ _,radical_density_at_every_larger_cutoff hC (le_max_right _ _)⟩

/-- The full eighteen-term witnesses have positive upper density exactly when
the project’s moving-cutoff radical hypothesis holds. -/
theorem moving_cutoff_equivalence : H2 ↔ PositiveUpperWitnessDensity :=
  moving_cutoff_equivalence_of_H1 (Erdos396ModeratePrimeTails.moderate_failures_density 18)

/-- If the moving-cutoff hypothesis holds, it holds at every sufficiently
large reciprocal exponent, at arbitrarily large endpoint bounds. -/
theorem eventual_cutoffs_of_H2 (h : H2) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ L : ℕ, ∃ N ≥ L, N < d*(radicalWitnesses d N).card := by
  obtain ⟨C,_,hC⟩ := moving_cutoff_equivalence.mp h
  exact ⟨C,fun _ hd => radical_density_at_every_larger_cutoff hC hd⟩

#print axioms moving_cutoff_count_bound
#print axioms moving_cutoff_approximation
#print axioms moving_cutoff_equivalence
#print axioms eventual_cutoffs_of_H2

end Erdos396CompatibilityDensity
