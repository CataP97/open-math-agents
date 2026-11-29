import DepthMinimum
import DigitH1
import DigitH2
import OMAReductions.R_Erdos396_erdos_396_R2

/-! Exact optimized loss and transfer to the uniform square-sieve step. -/

namespace Erdos396DigitOptimal

open Finset

def squareCost (k B M T : ℕ) : ℕ := (k+1)*(T/B+Nat.sqrt (M*T)+1)

def digitBand (B Y : ℕ) : Finset ℕ := (Ioc B Y).filter Nat.Prime

def optimizedLoss (k B T Y : ℕ) : ℕ :=
  (k+1)*∑ p∈digitBand B Y, optimalCost T p

def Compatible (k M Y t : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → Y<p →
    let n := M*(t+1)-1
    p∣n.descFactorial (k+1) → p∣n.centralBinom

/-- The R5 finite loss can be replaced by its primewise minimum. -/
theorem optimized_loss_le (k B T Y : ℕ) (R : ℕ → ℕ) :
    optimizedLoss k B T Y ≤ (k+1)*∑ p∈digitBand B Y, digitCost T p (R p) := by
  apply Nat.mul_le_mul_left
  exact sum_le_sum (fun p hp => optimal_cost_le_cost ((mem_filter.mp hp).2.two_le) (R p))

def FixedFrontier : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k<B ∧
    ∃ T Y : ℕ, ∃ G : Finset ℕ, G⊆range T ∧
      squareCost k B (B.factorial^((k+1)^2)) T + optimizedLoss k B T Y < G.card ∧
      ∀ t∈G, Compatible k (B.factorial^((k+1)^2)) Y t

theorem fixed_frontier_iff : OMA.R_Erdos396_erdos_396_R5.H3 ↔ FixedFrontier := by
  constructor
  · intro h k
    obtain ⟨B,hB,hk,T,Y,R,G,hGT,hSize,hGood⟩ := h k
    refine ⟨B,hB,hk,T,Y,G,hGT,?_,hGood⟩
    exact (Nat.add_le_add_left (optimized_loss_le k B T Y R) _).trans_lt hSize
  · intro h k
    obtain ⟨B,hB,hk,T,Y,G,hGT,hSize,hGood⟩ := h k
    exact ⟨B,hB,hk,T,Y,optimalDepth T,G,hGT,hSize,hGood⟩

def UniformFrontier : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k<B ∧ ∀ M : ℕ, k+1<M →
    (∀ p : ℕ, p.Prime → p∣M → p ≤ B) →
    ∃ T Y : ℕ, ∃ G : Finset ℕ, G⊆range T ∧
      squareCost k B M T + optimizedLoss k B T Y < G.card ∧
      ∀ t∈G, Compatible k M Y t

/-- The uniform digit frontier yields the exact registered R2.H2 using
the merged digit lemmas. Conversely the original step permits Y=B. -/
theorem uniform_frontier_iff : OMA.R_Erdos396_erdos_396_R2.H2 ↔ UniformFrontier := by
  constructor
  · intro h k
    obtain ⟨B,hB,hk,hM⟩ := h k
    refine ⟨B,hB,hk,?_⟩
    intro M hSize hSmooth
    obtain ⟨T,G,hGT,hG,hGood⟩ := hM M hSize hSmooth
    exact ⟨T,B,G,hGT,by simpa [optimizedLoss,digitBand,squareCost] using hG,hGood⟩
  · intro h k
    obtain ⟨B,hB,hk,hM⟩ := h k
    refine ⟨B,hB,hk,?_⟩
    intro M hSize hSmooth
    obtain ⟨T,Y,G,hGT,hG,hGood⟩ := hM M hSize hSmooth
    obtain ⟨G',hGT',hG',hGood'⟩ := OMA.R_Erdos396_erdos_396_R5.digit_step
      projectH1 projectH2 (R:=optimalDepth T) hk hSize hSmooth hGT hG hGood
    exact ⟨T,G',hGT',hG',hGood'⟩

def noSavingBand (T B Y : ℕ) : Finset ℕ :=
  (digitBand B Y).filter (fun p => 2*T<p^2)

/-- A necessary finite constraint on any cutoff proposed for the
optimized digit frontier. Its contribution is exact on this band. -/
theorem mandatory_wide_band {k B M T Y : ℕ} {G : Finset ℕ}
    (hB : 2 ≤ B) (hGT : G⊆range T)
    (hLoss : squareCost k B M T + optimizedLoss k B T Y < G.card) :
    squareCost k B M T + (k+1)*∑ p∈noSavingBand T B Y, (T/p+1) < T := by
  have hEq : (∑ p∈noSavingBand T B Y, (T/p+1)) =
      ∑ p∈noSavingBand T B Y, optimalCost T p := by
    apply sum_congr rfl
    intro p hp
    obtain ⟨hpBand,hpSq⟩ := mem_filter.mp hp
    obtain ⟨hpIoc,hpP⟩ := mem_filter.mp hpBand
    have hp2 := (mem_Ioc.mp hpIoc).1
    exact (no_saving_above_sqrt_twice hpP (by omega) hpSq).symm
  have hSum : (∑ p∈noSavingBand T B Y, optimalCost T p) ≤
      ∑ p∈digitBand B Y, optimalCost T p :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have hT : G.card ≤ T := (card_le_card hGT).trans_eq (card_range T)
  rw [hEq]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hSum) _).trans_lt (hLoss.trans_le hT)

/-- A checked example where the square estimate fits but the
unavoidable wide-prime digit cost already makes the margin impossible. -/
theorem blocked_cutoff_example :
    ¬ ∃ G : Finset ℕ, G⊆range 500 ∧
      squareCost 3 13 5 500 + optimizedLoss 3 13 500 47 < G.card := by
  rintro ⟨G,hGT,hLoss⟩
  have h := mandatory_wide_band (by decide) hGT hLoss
  have hSquare : squareCost 3 13 5 500=356 := by decide +kernel
  have hBand : 4*∑ p∈noSavingBand 500 13 47, (500/p+1)=200 := by decide +kernel
  change squareCost 3 13 5 500 + 4*∑ p∈noSavingBand 500 13 47, (500/p+1)<500 at h
  rw [hSquare,hBand] at h
  omega

#print axioms optimized_loss_le
#print axioms fixed_frontier_iff
#print axioms uniform_frontier_iff
#print axioms mandatory_wide_band
#print axioms blocked_cutoff_example

end Erdos396DigitOptimal
