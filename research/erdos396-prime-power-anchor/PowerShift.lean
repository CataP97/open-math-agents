import WitnessCertificate
import Mathlib.Tactic

/-! Kummer carries transfer across a shift below a prime-power divisor.
The carries contributed by the shift in the zero lower digits are additional. -/

namespace Erdos396PowerShift

open Finset Erdos396Witness

private theorem margin_of_dvd {x m q h : ℕ} (mq : m ∣ q) (mx : m ∣ x)
    (qpos : 0 < q) (short : h < m) : x%q+h < q := by
  have xm : m ∣ x%q := by
    rw [Nat.mod_eq_sub_mul_div]
    exact Nat.dvd_sub mx (dvd_mul_of_dvd_left mq _)
  have r_lt := Nat.mod_lt x qpos
  have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt r_lt) (Nat.dvd_sub mq xm)
  omega

private theorem shift_remainder {x h q : ℕ} (within : x%q+h < q) :
    (x+h)%q=x%q+h := by
  have hp : h < q := by omega
  rw [Nat.add_mod,Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt within]

/-- High carries from x and low carries from h both survive in x+h. -/
theorem carry_add {p x h e levels : ℕ} (pp : 0 < p) (pdiv : p^e ∣ x)
    (short : h < p^e) (cut : e+1 ≤ levels) :
    carryCount p x levels + carryCount p h (e+1) ≤ carryCount p (x+h) levels := by
  let A := (Ico 1 levels).filter (fun i => p^i ≤ x%p^i + x%p^i)
  let B := (Ico 1 (e+1)).filter (fun i => p^i ≤ h%p^i + h%p^i)
  let C := (Ico 1 levels).filter (fun i => p^i ≤ (x+h)%p^i + (x+h)%p^i)
  change A.card+B.card ≤ C.card
  have above {i : ℕ} (active : i ∈ A) : e < i := by
    by_contra! le
    have zero : x%p^i=0 := Nat.mod_eq_zero_of_dvd ((pow_dvd_pow p le).trans pdiv)
    have necessary := (Finset.mem_filter.mp active).2
    rw [zero,zero_add] at necessary
    exact (pow_pos pp i).not_ge necessary
  have separate : Disjoint A B := Finset.disjoint_left.mpr fun i ai bi => by
    have upper := (Finset.mem_Ico.mp (Finset.mem_filter.mp bi).1).2
    have low := above ai
    omega
  rw [←Finset.card_union_of_disjoint separate]
  apply Finset.card_le_card
  intro i hi
  rcases Finset.mem_union.mp hi with ai | bi
  · obtain ⟨position,paid⟩ := Finset.mem_filter.mp ai
    have high := above ai
    have margin := margin_of_dvd (pow_dvd_pow p high.le) pdiv (pow_pos pp i) short
    apply Finset.mem_filter.mpr
    refine ⟨position,?_⟩
    rw [shift_remainder margin]
    omega
  · obtain ⟨position,paid⟩ := Finset.mem_filter.mp bi
    obtain ⟨ip,ie⟩ := Finset.mem_Ico.mp position
    have zero := Nat.mod_eq_zero_of_dvd ((pow_dvd_pow p (show i ≤ e by omega)).trans pdiv)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨ip,by omega⟩,?_⟩
    rw [Nat.add_mod,zero,zero_add,Nat.mod_mod]
    exact paid

/-- The central binomial valuation is the finite carry count above twice its argument. -/
theorem central_valuation {p n levels : ℕ} (pr : p.Prime) (upper : n+n < p^levels) :
    n.centralBinom.factorization p=carryCount p n levels := by
  by_cases zero : n=0
  · subst n
    have no : (Ico 1 levels).filter (fun i => p^i ≤ 0%p^i+0%p^i)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i h
      have hp := (Finset.mem_filter.mp h).2
      simp only [Nat.zero_mod,zero_add] at hp
      exact (pow_pos pr.pos i).not_ge hp
    rw [carryCount,no]
    simp
  have np : n+n≠0 := by omega
  have logs := (Nat.log_lt_iff_lt_pow pr.one_lt np).mpr upper
  simpa only [Nat.centralBinom_eq_two_mul_choose,two_mul,carryCount] using
    Nat.factorization_choose' (n:=n) (k:=n) pr logs

/-- A shift below the supplied prime power adds all of its own Kummer carries. -/
theorem valuation_add {p x h e levels : ℕ} (pr : p.Prime) (pdiv : p^e ∣ x)
    (short : h < p^e) (cut : e+1 ≤ levels) (upper : (x+h)+(x+h) < p^levels) :
    x.centralBinom.factorization p + h.centralBinom.factorization p ≤ 
      (x+h).centralBinom.factorization p := by
  have hBound : h+h < p^(e+1) := by
    rw [pow_succ]
    have scale := Nat.mul_le_mul_left (p^e) pr.two_le
    omega
  rw [central_valuation pr (levels:=levels) (by omega : x+x < p^levels),
    central_valuation pr hBound,central_valuation pr upper]
  exact carry_add pr.pos pdiv short cut

end Erdos396PowerShift

#print axioms Erdos396PowerShift.carry_add
#print axioms Erdos396PowerShift.central_valuation
#print axioms Erdos396PowerShift.valuation_add
