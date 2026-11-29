import OrderLayers
import SourceBudgets
import MersenneExponents
import CrossValuation

/-! The order-layer count consumes units in the binary valuation budget. -/

namespace Erdos1052SquarefreeOrders

open Finset
open Erdos1052SinkBudgets
open Erdos1052Fermat128 (prime_F)

def core : Finset ℕ := {3,5,7,19,31,223,607}

private theorem core_data {q : ℕ} (hq : q ∈ core) :
    q.Prime ∧ q ≠ 2 ∧ q < 2626 := by
  simp only [core,mem_insert,mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem twice_power_card_le_divisors {m : ℕ} (hm : m ≠ 0) :
    2^m.primeFactors.card ≤ m.divisors.card := by
  rw [Nat.card_divisors hm]
  calc
    _ = ∏ _ ∈ m.primeFactors, (2:ℕ) := by simp
    _ ≤ _ := prod_le_prod' (fun p hp => by
      have hpP := Nat.prime_of_mem_primeFactors hp
      have hpPos := hpP.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hp)
      omega)

private theorem unit_of_binary {p : ℕ} (hp : p%4=1) : (1+p).factorization 2 = 1 := by
  have hd : 2 ∣ 1+p := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hn : 1+p ≠ 0 := by omega
  have hpos := Nat.prime_two.factorization_pos_of_dvd hn hd
  have hnot : ¬2^2 ∣ 1+p := by
    intro hh
    have hh' := Nat.mod_eq_zero_of_dvd hh
    norm_num at hh'
    omega
  by_contra hh
  exact hnot ((Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr (by omega))

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1200000 in
/-- Each odd cyclotomic layer forces a simple prime and costs one binary valuation unit. -/
theorem branch_layer_budget {n k m : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hcard : 2 ≤ S.card) (hDen : ∀ p ∈ S, S.card+3 ≤ p)
    (hProd : ∏ p ∈ S, (((p : ℚ)+1)/((p : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (hcore : ∀ p ∈ core, p ∣ n)
    (he : n.factorization 65537 = 2^k*m) (hm : Odd m)
    (hs : Squarefree (65537^(n.factorization 65537)+1))
    (hSimple : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 65537^(n.factorization 65537)+1 →
      p%49152=1 ∧ 1179649≤p ∧ n.factorization p=1) :
    let Q := (65537^(n.factorization 65537)+1).primeFactors.erase 2
    m.divisors.card ≤ Q.card ∧
    22+S.card+Q.card ≤ padicValNat 2 n ∧
    22+S.card+2^m.primeFactors.card ≤ padicValNat 2 n := by
  intro Q
  let v (p : ℕ) := (1+p^n.factorization p).factorization 2
  have epos : 0 < n.factorization 65537 := by
    rw [he]
    exact Nat.mul_pos (Nat.two_pow_pos _) hm.pos
  have hF : 65537 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨prime_F,Nat.dvd_of_factorization_pos epos.ne',hn.2.ne'⟩
  have hW : core ⊆ n.primeFactors := fun q hq =>
    Nat.mem_primeFactors.mpr ⟨(core_data hq).1,hcore q hq,hn.2.ne'⟩
  have hWnS (q) (hq : q ∈ core) : q ∉ S := by
    intro hs'
    have hlo := admissible_prime_ge_2626 hcard hDen hProd hs'
    have hhi := (core_data hq).2.2
    omega
  have hWone (q) (hq : q ∈ core) : n.factorization q=1 := by
    have hmem : q ∈ n.primeFactors \ insert 2 S :=
      mem_sdiff.mpr ⟨hW hq,fun hk => (mem_insert.mp hk).elim (core_data hq).2.1 (hWnS q hq)⟩
    exact ((simple_complement_characterization hS).mp hmem).2.2
  have hSsub : S ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hpP,_,hp2⟩ := (hS p).mp hp
    exact Nat.mem_primeFactors.mpr
      ⟨hpP,(dvd_pow_self p (by decide : (2:ℕ)≠0)).trans hp2,hn.2.ne'⟩
  have qdata (p) (hp : p ∈ Q) : p.Prime ∧ p ≠ 2 ∧ p ∣ 65537^(n.factorization 65537)+1 := by
    obtain ⟨h2,hp'⟩ := mem_erase.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hp',h2,Nat.dvd_of_mem_primeFactors hp'⟩
  have hQsub : Q ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hpP,hp2,hpd⟩ := qdata p hp
    have hpos : 0 < (1+65537^n.factorization 65537).factorization p :=
      hpP.factorization_pos_of_dvd (by positivity) (by simpa only [Nat.add_comm 1] using hpd)
    have hle := single_le_sum (f := fun q => (1+q^n.factorization q).factorization p)
      (fun _ _ => Nat.zero_le _) hF
    have hzero : (2:ℕ).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd
      (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hpP Nat.prime_two).mp h))
    rw [successor_valuation_balance hn p,hzero,zero_add] at hle
    exact Nat.mem_primeFactors.mpr
      ⟨hpP,Nat.dvd_of_factorization_pos (hpos.trans_le hle).ne',hn.2.ne'⟩
  have hQdata (p) (hp : p ∈ Q) : p%49152=1 ∧ 1179649≤p ∧ n.factorization p=1 := by
    obtain ⟨hpP,hp2,hpd⟩ := qdata p hp
    exact hSimple p hpP hp2 hpd
  have hWQ : Disjoint core Q := disjoint_left.mpr (fun p hp hq => by
    have h1 := (core_data hp).2.2
    have h2 := (hQdata p hq).2.1
    omega)
  have hAllS : Disjoint (core ∪ Q) S := by
    apply disjoint_left.mpr
    intro p hp hSp
    rcases mem_union.mp hp with hpW | hpQ
    · exact hWnS p hpW hSp
    · have h1 := (hQdata p hpQ).2.2
      obtain ⟨hpP,_,hSq⟩ := (hS p).mp hSp
      have h2 := (hpP.pow_dvd_iff_le_factorization hn.2.ne').mp hSq
      omega
  have hWsum : (∑ p ∈ core, v p) = 23 := calc
    _ = ∑ p ∈ core, (1+p).factorization 2 := by
      apply sum_congr rfl
      intro p hp
      simp only [v,hWone p hp,pow_one]
    _ = _ := by decide +kernel
  have hQsum : (∑ p ∈ Q, v p) = Q.card := calc
    _ = ∑ _ ∈ Q, 1 := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨hmod,_,hval⟩ := hQdata p hp
      have hfour := Nat.mod_mod_of_dvd p (by decide : 4 ∣ 49152)
      rw [hmod] at hfour
      simpa only [v,hval,pow_one] using unit_of_binary hfour.symm
    _ = _ := by simp
  have hSsum : S.card ≤ ∑ p ∈ S, v p := by
    rw [card_eq_sum_ones]
    apply sum_le_sum
    intro p hp
    obtain ⟨hpP,hp2,_⟩ := (hS p).mp hp
    have ho : Odd (p^n.factorization p) := (hpP.odd_of_ne_two hp2).pow
    have hd : 2 ∣ 1+p^n.factorization p := by
      rw [add_comm,←even_iff_two_dvd]
      exact ho.add_one
    exact Nat.prime_two.factorization_pos_of_dvd (by omega) hd
  have hAll : (core ∪ Q) ∪ S ⊆ n.primeFactors := union_subset (union_subset hW hQsub) hSsub
  have hsum := sum_le_sum_of_subset (f:=v) hAll
  have hledger : (∑ p ∈ n.primeFactors, v p) = padicValNat 2 n+1 := two_valuation_balance hn
  rw [sum_union hAllS,sum_union hWQ,hWsum,hQsum,hledger] at hsum
  have hLayer : m.divisors.card ≤ Q.card := by
    dsimp only [Q]
    rw [he]
    exact odd_part_layer_count (by decide : 3 ≤ 65537) hm (by simpa only [he] using hs)
  have hDiv := twice_power_card_le_divisors hm.pos.ne'
  refine ⟨hLayer,by omega,by omega⟩

#print axioms twice_power_card_le_divisors
#print axioms branch_layer_budget

end Erdos1052SquarefreeOrders
