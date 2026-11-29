import CoreCapacity
import PrimitiveRootSet

/-! Charge two descendants and the root itself to the exact 2-adic balance. -/

namespace Erdos1052Repeated17

open Finset Erdos1052BinaryLayers

private theorem two_valuation_ledger {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∑ q∈n.primeFactors, (componentNext n q).factorization 2) = 1+n.factorization 2 := by
  have hProd : (∏ q∈n.primeFactors, componentNext n q)=2*n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have h := congrArg (fun x : ℕ => x.factorization 2) hProd
  change (∏ q∈n.primeFactors, componentNext n q).factorization 2=(2*n).factorization 2 at h
  have hnz (q : ℕ) (_ : q∈n.primeFactors) : componentNext n q≠0 := by unfold componentNext; positivity
  rw [Nat.factorization_prod_apply hnz,Nat.factorization_mul (by decide) hn.2.ne',
    Finsupp.add_apply,Nat.prime_two.factorization_self] at h
  exact h

private theorem odd_component_charge {p n : ℕ} (hp : p.Prime) (hp2 : p≠2) :
    1 ≤ (componentNext n p).factorization 2 := by
  have ho : Odd (p^n.factorization p) := (hp.odd_of_ne_two hp2).pow
  have he : Even (componentNext n p) := (by decide : Odd (1:ℕ)).add_odd ho
  exact Nat.prime_two.factorization_pos_of_dvd (by unfold componentNext; positivity) (even_iff_two_dvd.mp he)

private theorem occupied_data {p : ℕ} (hp : p∈occupied) : p.Prime ∧ p≠2 ∧ p≠17 ∧ p%16≠1 := by
  have hp' : p=3 ∨ p=7 ∨ p=11 ∨ p=31 := by
    simpa only [occupied,mem_insert,mem_singleton] using hp
  rcases hp' with rfl | rfl | rfl | rfl <;> decide

private theorem core_charge {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : UniqueSeventeen n) (hD : ∀ p∈occupied, p∣n) :
    12 ≤ ∑ p∈occupied, (componentNext n p).factorization 2 := by
  let v (p : ℕ) := (componentNext n p).factorization 2
  have lower {p k : ℕ} (hp : p∈occupied) (hPower : (2:ℕ)^k∣p+1) : k ≤ v p := by
    obtain ⟨hPrime,hTwo,h17,_⟩ := occupied_data hp
    have hV := odd_simple hn hu hPrime hTwo h17 (hD p hp)
    have hDiv := successor_supply hV hPower
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by unfold componentNext; positivity)).mp hDiv
  have h3 : 2 ≤ v 3 := lower (by decide) (by decide)
  have h7 : 3 ≤ v 7 := lower (by decide) (by decide)
  have h11 : 2 ≤ v 11 := lower (by decide) (by decide)
  have h31 : 5 ≤ v 31 := lower (by decide) (by decide)
  change 12 ≤ ∑ p∈occupied, v p
  rw [occupied,sum_insert (by decide : 3∉({7,11,31}:Finset ℕ)),
    sum_insert (by decide : 7∉({11,31}:Finset ℕ)),
    sum_insert (by decide : 11∉({31}:Finset ℕ)),sum_singleton]
  omega

/-- The 2-adic budget reserves twelve copies for the four occupied
vertices, and one copy each for each selected root and two descendants. -/
theorem binary_budget {n : ℕ} {U : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : UniqueSeventeen n) (hCore : ∀ p∈coreSuppliers, p∣n) (hOcc : ∀ p∈occupied, p∣n)
    (hU : ∀ p∈U, p∈n.primeFactors ∧ n.factorization p=1 ∧ p%32=17 ∧ 17<p) :
    3*U.card+12 ≤ n.factorization 2 := by
  obtain ⟨T,hT,hTC⟩ := choose_descendants hn hu hCore (fun p hp => by
    obtain ⟨hN,hV,h17,_⟩ := hU p hp
    exact ⟨hN,hV,h17⟩)
  have hTOut {p : ℕ} (hp : p∈T) : p∈outside n := (mem_sdiff.mp (hT hp)).1
  have hUT : Disjoint U T := by
    apply disjoint_left.mpr
    intro p hp ht
    have hmod := (hU p hp).2.2.1
    exact (mem_filter.mp (hTOut ht)).2.2 (by omega)
  let V := U∪T
  have hVCard : V.card=3*U.card := by
    dsimp only [V]
    rw [card_union_of_disjoint hUT,hTC]
    omega
  have hVSub : V⊆n.primeFactors := by
    apply union_subset
    · exact fun p hp => (hU p hp).1
    · exact fun p hp => (mem_filter.mp (hTOut hp)).1
  have hVOcc : Disjoint V occupied := by
    apply disjoint_left.mpr
    intro p hp hc
    rcases mem_union.mp hp with hpU | hpT
    · have h := (hU p hpU).2.2.1
      exact (occupied_data hc).2.2.2 (by omega)
    · exact (mem_sdiff.mp (hT hpT)).2 hc
  have h17Out : 17∉V∪occupied := by
    intro h
    rcases mem_union.mp h with hV | hOcc'
    · rcases mem_union.mp hV with hU' | hT'
      · exact (Nat.lt_irrefl 17) ((hU 17 hU').2.2.2)
      · exact (mem_filter.mp (hTOut hT')).2.2 (by decide)
    · exact (occupied_data hOcc').2.2.1 rfl
  have hOccSub : occupied⊆n.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(occupied_data hp).1,hOcc p hp,hn.2.ne'⟩
  have h17Sq := ((hu 17).mpr rfl).2.2
  have h17N : 17∈n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide,(dvd_pow_self 17 (by decide : (2:ℕ)≠0)).trans h17Sq,hn.2.ne'⟩
  let v (p : ℕ) := (componentNext n p).factorization 2
  have h17Val : 1≤v 17 := odd_component_charge (by decide) (by decide)
  have hVVal : V.card ≤ ∑ p∈V, v p := by
    rw [card_eq_sum_ones]
    apply sum_le_sum
    intro p hp
    have hp2 : p≠2 := by
      rcases mem_union.mp hp with h | h
      · have h17 := (hU p h).2.2.2
        omega
      · exact (mem_filter.mp (hTOut h)).2.1
    exact odd_component_charge (Nat.prime_of_mem_primeFactors (hVSub hp)) hp2
  have hW : insert 17 (V∪occupied)⊆n.primeFactors := insert_subset h17N (union_subset hVSub hOccSub)
  have hLe := sum_le_sum_of_subset_of_nonneg (f:=v) hW (fun _ _ _ => Nat.zero_le _)
  have hAll : ∑ p∈n.primeFactors, v p=1+n.factorization 2 := two_valuation_ledger hn
  have hCoreVal : 12 ≤ ∑ p∈occupied, v p := core_charge hn hu hOcc
  rw [sum_insert h17Out,sum_union hVOcc,hAll] at hLe
  omega

/-- Specialization to the compulsory core of the surviving repeated-17 step. -/
theorem registered_repeated17_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : UniqueSeventeen n) (ha : padicValNat 2 n%8=4)
    (hRequired : ∀ p∈({3,7,11,13,31,43,61,67,127}:Finset ℕ), p∣n) :
    3*(2^(padicValNat 2 n/4).primeFactors.card-1)+12 ≤ padicValNat 2 n := by
  have h3 : 3∣n := hRequired 3 (by decide)
  have h11 : 11∣n := hRequired 11 (by decide)
  have hCore : ∀ p∈coreSuppliers, p∣n := by
    intro p hp
    apply hRequired p
    simp only [coreSuppliers,mem_insert,mem_singleton] at hp
    simp only [mem_insert,mem_singleton]
    tauto
  have hOcc : ∀ p∈occupied, p∣n := by
    intro p hp
    apply hRequired p
    simp only [occupied,mem_insert,mem_singleton] at hp
    simp only [mem_insert,mem_singleton]
    tauto
  let m := padicValNat 2 n/4
  have hm : Odd m := Nat.odd_iff.mpr (by dsimp only [m]; omega)
  have hFact := Nat.factorization_def n Nat.prime_two
  have hA : n.factorization 2=4*m := by dsimp only [m]; omega
  obtain ⟨U,hC,hU⟩ := every_nontrivial_layer_has_source hn hu hm hA h3 h11
  have hB := binary_budget hn hu hCore hOcc hU
  rw [hC,hFact] at hB
  exact hB

#print axioms two_valuation_ledger
#print axioms core_charge
#print axioms binary_budget
#print axioms registered_repeated17_budget

end Erdos1052Repeated17
