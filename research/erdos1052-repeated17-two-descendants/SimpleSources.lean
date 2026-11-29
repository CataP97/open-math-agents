import SeedSupport

/-! In the repeated-17 branch, each other odd prime has at most one supplier. -/

namespace Erdos1052Repeated17

open Finset Erdos1052BinaryLayers

def UniqueSeventeen (n : ℕ) : Prop :=
  ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17

def outside (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => p≠2 ∧ p%16≠1)

theorem odd_simple {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : UniqueSeventeen n) (hp : p.Prime) (hp2 : p≠2) (hp17 : p≠17) (hpD : p∣n) :
    n.factorization p=1 := by
  have hlo := hp.factorization_pos_of_dvd hn.2.ne' hpD
  have hhi : ¬ 2 ≤ n.factorization p := fun h => hp17 ((hu p).mp
    ⟨hp,hp2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
  omega

theorem outside_simple {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : UniqueSeventeen n) (hp : p∈outside n) :
    p∈n.primeFactors ∧ p.Prime ∧ p≠2 ∧ n.factorization p=1 := by
  obtain ⟨hpN,hp2,hp16⟩ := mem_filter.mp hp
  obtain ⟨hP,hD,_⟩ := Nat.mem_primeFactors.mp hpN
  have hp17 : p≠17 := fun h => hp16 (h.symm ▸ (by decide : 17%16=1))
  exact ⟨hpN,hP,hp2,odd_simple hn hu hP hp2 hp17 hD⟩

theorem outside_of_successor {n p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p∈n.primeFactors) (hv : n.factorization p=1)
    (hr : r.Prime) (hr2 : r≠2) (hr16 : r%16≠1) (hrD : r∣p+1) :
    r∈outside n := by
  have hD : r∣componentNext n p := by rwa [componentNext,hv,pow_one,Nat.add_comm]
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr,component_support hn hp hr hr2 hD,hn.2.ne'⟩,hr2,hr16⟩

theorem successor_supply {n p r : ℕ} (hv : n.factorization p=1) (h : r∣p+1) :
    r∣componentNext n p := by rwa [componentNext,hv,pow_one,Nat.add_comm]

theorem unique_supplier {n r p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (hr2 : r≠2) (hvr : n.factorization r=1)
    (hp : p∈n.primeFactors) (hq : q∈n.primeFactors)
    (hpD : r∣componentNext n p) (hqD : r∣componentNext n q) :
    p=q := by
  by_contra hne
  let v (x : ℕ) := (componentNext n x).factorization r
  have hsum : ∑ x∈n.primeFactors, v x=1 := (valuation_ledger hn hr hr2).trans hvr
  rw [←Finset.add_sum_erase _ _ hp] at hsum
  have hpPos : 0<v p := hr.factorization_pos_of_dvd (by unfold componentNext; positivity) hpD
  have hqPos : 0<v q := hr.factorization_pos_of_dvd (by unfold componentNext; positivity) hqD
  have hqLe := Finset.single_le_sum (f:=v) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨Ne.symm hne,hq⟩)
  omega

theorem no_square_supplier {n r p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (hr2 : r≠2) (hvr : n.factorization r=1) (hp : p∈n.primeFactors) :
    ¬ r^2∣componentNext n p := by
  intro hSquare
  have hPos := (hr.pow_dvd_iff_le_factorization (n:=componentNext n p)
    (by unfold componentNext; positivity)).mp hSquare
  have hsum := (valuation_ledger hn hr hr2).trans hvr
  have hLe := Finset.single_le_sum (f:=fun x => (componentNext n x).factorization r)
    (fun _ _ => Nat.zero_le _) hp
  omega

#print axioms odd_simple
#print axioms outside_simple
#print axioms outside_of_successor
#print axioms unique_supplier
#print axioms no_square_supplier

end Erdos1052Repeated17
