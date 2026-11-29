import UnitaryLedger
import Mathlib.Data.Nat.Log

/-! Propagation of simple support along largest-prime descents. -/

namespace Erdos1052Descent

open Relation Finset

def largest (p : ℕ) := (p+1).primeFactors.sup id

def Down (p r : ℕ) : Prop := p.Prime ∧ p ≠ 2 ∧ largest p = r

def RepeatedSpec (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n

def Simple (n p : ℕ) : Prop :=
  p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p=1

/-- The largest prime factor is at most half the successor of an odd prime. -/
theorem down_spec {p r : ℕ} (edge : Down p r) :
    r.Prime ∧ r ∣ p+1 ∧ 2*r ≤ p+1 ∧ r < p := by
  obtain ⟨pp,p2,rfl⟩ := edge
  have even : 2 ∣ p+1 := by
    have nr := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
    omega
  have one : 2 ∈ (p+1).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even,Nat.succ_ne_zero _⟩
  obtain ⟨q,hq,eq⟩ := Finset.exists_mem_eq_sup (p+1).primeFactors ⟨2,one⟩ id
  have maxMem : largest p ∈ (p+1).primeFactors := by simpa [largest,eq] using hq
  obtain ⟨qp,div,_⟩ := Nat.mem_primeFactors.mp maxMem
  have proper : largest p ≠ p+1 := by
    intro h
    have hPrime : (p+1).Prime := h ▸ qp
    have := (Nat.dvd_prime hPrime).mp even
    have := pp.two_le
    omega
  obtain ⟨d,ed⟩ := div
  have bigD : 2 ≤ d := by
    by_contra! small
    have cases : d=0 ∨ d=1 := by omega
    rcases cases with rfl|rfl
    · simp at ed
    · exact proper (by simpa using ed.symm)
  have contract : 2*largest p ≤ p+1 := by
    rw [ed,mul_comm 2 (largest p)]
    exact Nat.mul_le_mul_left _ bigD
  exact ⟨qp,⟨d,ed⟩,contract,by have := pp.two_le; omega⟩

theorem down_chain_le {s p : ℕ} (chain : ReflTransGen Down s p) : p ≤ s := by
  induction chain with
  | refl => exact le_rfl
  | tail _ edge ih => exact (down_spec edge).2.2.2.le.trans ih

theorem simple_of_outside {n p : ℕ} {S : Finset ℕ} (spec : RepeatedSpec n S)
    (mem : p ∈ n.primeFactors) (p2 : p ≠ 2) (outside : p ∉ S) : Simple n p := by
  obtain ⟨pp,div,nz⟩ := Nat.mem_primeFactors.mp mem
  have pos := pp.factorization_pos_of_dvd nz div
  have low : ¬2 ≤ n.factorization p := fun h => outside
    ((spec p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization nz).mpr h⟩)
  exact ⟨mem,p2,by omega⟩

theorem successor_valuation_le {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (simple : Simple n p) (qp : q.Prime) (q2 : q ≠ 2) :
    (p+1).factorization q ≤ n.factorization q := by
  have balance := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have total := Erdos1052RepeatedValuation.exponent_sum_of_balance hn.2.ne' qp q2 balance
  have bound := Finset.single_le_sum (f := fun r => (r^n.factorization r+1).factorization q)
    (fun _ _ => Nat.zero_le _) simple.1
  rwa [← total,simple.2.2,pow_one] at bound

private theorem successor_support {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (simple : Simple n p) (qp : q.Prime) (q2 : q ≠ 2) (div : q ∣ p+1) :
    q ∈ n.primeFactors := by
  have pos := qp.factorization_pos_of_dvd (Nat.succ_ne_zero _) div
  have val := successor_valuation_le hn simple qp q2
  exact Nat.mem_primeFactors.mpr ⟨qp,Nat.dvd_of_factorization_pos (pos.trans_le val).ne',hn.2.ne'⟩

/-- A chain stays simple until it ends at two or meets a repeated component. -/
theorem chain_provenance {n s p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : RepeatedSpec n S) (start : Simple n s) (chain : ReflTransGen Down s p) :
    p=2 ∨ Simple n p ∨ ∃ z ∈ S, ReflTransGen Down s z ∧ ReflTransGen Down z p := by
  induction chain with
  | refl => exact Or.inr (Or.inl start)
  | @tail a b sa step ih =>
    rcases ih with atTwo|simple|⟨z,hz,sz,za⟩
    · exact False.elim (step.2.1 atTwo)
    · by_cases two : b=2
      · exact Or.inl two
      by_cases inside : b ∈ S
      · exact Or.inr (Or.inr ⟨b,inside,sa.tail step,.refl⟩)
      have parent := down_spec step
      have mem := successor_support hn simple parent.1 two parent.2.1
      exact Or.inr (Or.inl (simple_of_outside spec mem two inside))
    · exact Or.inr (Or.inr ⟨z,hz,sz,za.tail step⟩)

theorem successor_log_bound {q p z : ℕ} (prime : q.Prime) (below : p ≤ z) :
    (p+1).factorization q ≤ Nat.log q (z+1) := by
  have div := (prime.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr le_rfl
  have size := Nat.le_of_dvd (Nat.succ_pos p) div
  exact (Nat.le_log_iff_pow_le prime.one_lt (Nat.succ_ne_zero z)).mpr
    (size.trans (Nat.add_le_add_right below 1))

theorem terminal_valuation_le_one (q : ℕ) (qp : q.Prime) : (3 : ℕ).factorization q ≤ 1 := by
  by_contra! high
  have div := (qp.pow_dvd_iff_le_factorization (by decide : (3 : ℕ) ≠ 0)).mpr
    (by omega : 2 ≤ (3 : ℕ).factorization q)
  have low : 2^2 ≤ q^2 := Nat.pow_le_pow_left qp.two_le _
  have upper := Nat.le_of_dvd (by decide : 0 < 3) div
  omega

/-- A repeated odd factor at a descendant is in the kernel, or its
valuation is bounded by a previously crossed repeated component. -/
theorem repeated_or_crossed {n s p q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : RepeatedSpec n S) (start : Simple n s) (chain : ReflTransGen Down s p)
    (qp : q.Prime) (q2 : q ≠ 2) (val : 2 ≤ (p+1).factorization q) :
    q ∈ S ∨ ∃ z ∈ S, ReflTransGen Down s z ∧ ReflTransGen Down z p ∧
      (p+1).factorization q ≤ Nat.log q (z+1) := by
  rcases chain_provenance hn spec start chain with atTwo|simple|⟨z,hz,sz,zp⟩
  · rw [atTwo] at val
    change 2 ≤ (3 : ℕ).factorization q at val
    have := terminal_valuation_le_one q qp
    omega
  · have enough := val.trans (successor_valuation_le hn simple qp q2)
    exact Or.inl ((spec q).mpr ⟨qp,q2,(qp.pow_dvd_iff_le_factorization hn.2.ne').mpr enough⟩)
  · exact Or.inr ⟨z,hz,sz,zp,successor_log_bound qp (down_chain_le zp)⟩

theorem bounded_kernel_valuation {n s p q M : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (spec : RepeatedSpec n S)
    (start : Simple n s) (chain : ReflTransGen Down s p)
    (limit : ∀ z ∈ S, z ≤ M) (qp : q.Prime) (q2 : q ≠ 2) (qS : q ∉ S)
    (val : 2 ≤ (p+1).factorization q) :
    (p+1).factorization q ≤ Nat.log q (M+1) := by
  obtain ⟨z,hz,_,zp,_⟩ := (repeated_or_crossed hn spec start chain qp q2 val).resolve_left qS
  exact successor_log_bound qp ((down_chain_le zp).trans (limit z hz))

/-- Fixing the only repeated prime gives the required uniform bound for
every other odd prime along all descents from any simple source. -/
theorem singleton_valuation {n t s p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : RepeatedSpec n {t}) (start : Simple n s) (chain : ReflTransGen Down s p)
    (qp : q.Prime) (q2 : q ≠ 2) (qt : q ≠ t) (val : 2 ≤ (p+1).factorization q) :
    (p+1).factorization q ≤ Nat.log q (t+1) :=
  bounded_kernel_valuation hn spec start chain
    (fun _ hz => (Finset.mem_singleton.mp hz).le) qp q2
    (fun h => qt (Finset.mem_singleton.mp h)) val

theorem singleton_square_floor {n t s p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : RepeatedSpec n {t}) (start : Simple n s) (chain : ReflTransGen Down s p)
    (qp : q.Prime) (q2 : q ≠ 2) (qt : q ≠ t) (val : 2 ≤ (p+1).factorization q) :
    q^2 ≤ t+1 := (Nat.le_log_iff_pow_le qp.one_lt (Nat.succ_ne_zero t)).mp
      (val.trans (singleton_valuation hn spec start chain qp q2 qt val))

end Erdos1052Descent

#print axioms Erdos1052Descent.down_spec
#print axioms Erdos1052Descent.down_chain_le
#print axioms Erdos1052Descent.successor_valuation_le
#print axioms Erdos1052Descent.chain_provenance
#print axioms Erdos1052Descent.repeated_or_crossed
#print axioms Erdos1052Descent.bounded_kernel_valuation
#print axioms Erdos1052Descent.singleton_valuation
#print axioms Erdos1052Descent.singleton_square_floor
