import MaximalLayers
import SupplyBounds
import UnitaryBalance

/-! The aggregate nonbinary supply at the maximal 65537-adic level. -/

namespace Erdos1052LayerParity

open Finset
open Erdos1052Fermat128
open private balance from UnitaryBalance

def oddComponentSupply (n q : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors.erase 2, (p^n.factorization p+1).factorization q

private theorem balance_split {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (h2 : 2 ∈ n.primeFactors) :
    n.factorization q = (2 ^ padicValNat 2 n + 1).factorization q + oddComponentSupply n q := by
  have h := balance hn hq hq2
  rw [← sum_erase_add _ _ h2] at h
  have hs : n.factorization q = oddComponentSupply n q + (2 ^ padicValNat 2 n + 1).factorization q := by
    simpa only [oddComponentSupply, componentValuation, Nat.factorization_def _ Nat.prime_two,
      Nat.add_comm 1] using h
  exact hs.trans (Nat.add_comm _ _)

/-- At the maximal level the 119 new binary primes each need an odd outside supply. -/
theorem maximal_odd_supplies {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h5 : 5∣n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hge : ∀ p∈S, 25000≤p) (hcap : S.card ≤ 121)
    (hF : 65537∈S) (hQ : 14379237889∈S)
    (ha : padicValNat 2 n % 32 = 16)
    (hmax : padicValNat 65537 (padicValNat 2 n) = 119)
    (hEven : ∀ p∈S, p%3=2 → Even (n.factorization p))
    (hE : 128 ≤ n.factorization 65537) :
    let T := (residueTwoPrimes (2^padicValNat 2 n+1)).erase 65537
    S = insert 65537 (insert 14379237889 T) ∧
    T.card = 119 ∧
    (∀ q∈T, Odd (oddComponentSupply n q)) ∧
    (∃ q∈T, 10^575 ≤ q) ∧
    127 + n.factorization 14379237889 ≤ ∑ q ∈ S, oddComponentSupply n q := by
  classical
  dsimp only
  let a := padicValNat 2 n
  obtain ⟨u, hnu⟩ : 65537^119 ∣ a := by
    rw [← hmax]
    exact pow_padicValNat_dvd
  have heq : a = u*65537^119 := hnu.trans (Nat.mul_comm _ _)
  have hu : u%32=16 := by
    change a%32=16 at ha
    have hx := ha
    rw [heq, Nat.mul_mod, power_F_mod32, mul_one, Nat.mod_mod] at hx
    exact hx
  have hLayer : binaryLayer u 119 = 2^a+1 := by
    unfold binaryLayer
    rw [← heq]
  have force : ∀ q : ℕ, q.Prime → q%3=2 → q ∣ 2^a+1 → q∈S :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.Erdos1052Factor.two_component_mod3_repeated
      hn h5 hS hge ha
  obtain ⟨cards, hCount, hOdd, hSteps⟩ := saturated_fresh_layers (u:=u) (k:=119) hu
    hcap hQ (fun p hp h3 hd => force p hp h3 (hLayer ▸ hd))
  dsimp only at hCount hOdd
  rw [hLayer] at hCount hOdd
  let T := (residueTwoPrimes (2^a+1)).erase 65537
  have hTsub : T⊆S := by
    intro q hq
    obtain ⟨hr,h3⟩ := mem_filter.mp (mem_erase.mp hq).2
    exact force q (Nat.prime_of_mem_primeFactors hr) h3 (Nat.dvd_of_mem_primeFactors hr)
  have fNot : 65537∉T := fun h => (mem_erase.mp h).1 rfl
  have qNot : 14379237889∉T := by
    intro h
    exact (by decide : 14379237889%3≠2) (mem_filter.mp (mem_erase.mp h).2).2
  have fNot2 : 65537∉ insert 14379237889 T := by simp [fNot]
  have hShape : S = insert 65537 (insert 14379237889 T) :=
    (eq_of_subset_of_card_le (insert_subset hF (insert_subset hQ hTsub)) (by
      rw [card_insert_of_notMem fNot2, card_insert_of_notMem qNot, hCount, cards])).symm
  have h2 : 2 ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hn.2.ne'⟩
    apply Nat.dvd_of_factorization_pos
    rw [Nat.factorization_def _ Nat.prime_two]
    intro hz
    exact (by decide : (0:ℕ)%32 ≠ 16) ((congrArg (fun t : ℕ => t%32) hz).symm.trans ha)
  have large : ∃ q∈T, 10^575 ≤ q := by
    obtain ⟨q, _, hnew, _, _, hc⟩ := hSteps 118 (by decide)
    change q ∈ residueTwoPrimes (binaryLayer u 119) at hnew
    rw [hLayer] at hnew
    have hq := Nat.prime_of_mem_primeFactors (mem_filter.mp hnew).1
    have hlarge := upper_layer_prime_size hq.two_le (mem_filter.mp hnew).2 hc
    have hne : q ≠ 65537 := ((show 65537 < 10^575 by decide +kernel).trans_le hlarge).ne'
    exact ⟨q, mem_erase.mpr ⟨hne, hnew⟩, hlarge⟩
  have hbF : (2^a+1).factorization 65537 = 120 := by
    change (2^padicValNat 2 n+1).factorization 65537 = 120
    rw [two_to_F_valuation ha, hmax]
  have hbQ : (2^a+1).factorization 14379237889 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (Q_not_from_two a)
  obtain ⟨odd, total⟩ := outside_supply_bounds hShape hCount fNot qNot
    (fun p hp => let ⟨pr, hne, _⟩ := (hS p).mp hp; balance_split hn pr hne h2)
    (fun p hp => hEven p (hTsub hp) (mem_filter.mp (mem_erase.mp hp).2).2)
    hOdd hbF hE hbQ
  exact ⟨hShape, hCount, odd, large, total⟩

#print axioms maximal_odd_supplies

end Erdos1052LayerParity
