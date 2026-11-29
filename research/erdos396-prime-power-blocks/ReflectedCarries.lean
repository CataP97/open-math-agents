import Erdos396PrimePowerBlocks
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Ring.Nat

/-! Pairing the central-binomial carries of complementary unit cofactors. -/

namespace Erdos396ReflectedCarries

open Finset

abbrev carry (p q j : ℕ) : Prop :=
  p^j ≤ q%p^j + q%p^j

private theorem complementary_remainders {N m q : ℕ} (hm : 0 < m)
    (hd : m ∣ N) (hq : q ≤ N) (hu : ¬m ∣ q) :
    q%m + (N-q)%m = m := by
  have hSum : q+(N-q)=N := by omega
  have hPositive : 0 < q%m :=
    Nat.pos_of_ne_zero (fun h => hu (Nat.dvd_iff_mod_eq_zero.mpr h))
  have hR := Nat.mod_lt q hm
  have hS := Nat.mod_lt (N-q) hm
  have hDvd : m ∣ q%m + (N-q)%m := by
    rw [Nat.dvd_iff_mod_eq_zero, ← Nat.add_mod, hSum]
    exact Nat.mod_eq_zero_of_dvd hd
  obtain ⟨a,ha⟩ := hDvd
  have hSmall : a < 2 := by
    by_contra! hLarge
    have hLe : m*2 ≤ m*a := Nat.mul_le_mul_left _ hLarge
    omega
  have hNe : a ≠ 0 := by
    intro hz
    rw [hz,Nat.mul_zero] at ha
    omega
  rw [show a=1 by omega,Nat.mul_one] at ha
  exact ha

theorem complementary_carries {p q s j : ℕ}
    (hp : 0 < p) (hOdd : Odd p) (hq : q ≤ p^s) (hu : ¬p ∣ q)
    (hj : 1 ≤ j) (hjs : j ≤ s) :
    carry p (p^s-q) j ↔ ¬carry p q j := by
  have hPower : p ∣ p^j := by
    simpa only [pow_one] using (pow_dvd_pow p hj)
  have hPair := complementary_remainders (pow_pos hp j)
    (pow_dvd_pow p hjs) hq (fun h => hu (hPower.trans h))
  have hOddMod : p^j%2=1 := Nat.odd_iff.mp (hOdd.pow)
  change p^j ≤ (p^s-q)%p^j + (p^s-q)%p^j ↔ ¬p^j ≤ q%p^j + q%p^j
  omega

theorem central_binomial_carry_count {p q s : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : q < p^s) :
    padicValNat p q.centralBinom = #{j ∈ Ico 1 (s+1) | carry p q j} := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hPow : q+q < p^(s+1) := by
    rw [pow_succ]
    have hLe : p^s*2 ≤ p^s*p := Nat.mul_le_mul_left _ (by omega)
    omega
  have hLog : Nat.log p (q+q) < s+1 := by
    by_cases hz : q = 0
    · subst q
      simp
    · exact (Nat.log_lt_iff_lt_pow hp.one_lt (show q+q ≠ 0 by omega)).mpr hPow
  change padicValNat p ((2*q).choose q) = _
  rw [two_mul]
  exact padicValNat_choose' hLog

/-- Each admissible carry position contributes exactly once to the two valuations. -/
theorem reflected_cofactor_valuations {p q s : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hOdd : Odd p) (hq : q < p^s) (hu : ¬p ∣ q) :
    padicValNat p q.centralBinom + padicValNat p (p^s-q).centralBinom = s := by
  have hPos : 0 < q := Nat.pos_of_ne_zero (fun h => hu (h ▸ dvd_zero p))
  have hRef : p^s-q < p^s := by omega
  rw [central_binomial_carry_count hp hp3 hq,central_binomial_carry_count hp hp3 hRef]
  have hFilter : (Ico 1 (s+1)).filter (carry p (p^s-q)) =
      (Ico 1 (s+1)).filter (fun j => ¬carry p q j) := by
    ext j
    simp only [mem_filter]
    refine and_congr_right (fun hj => ?_)
    obtain ⟨hL,hU⟩ := mem_Ico.mp hj
    exact complementary_carries hp.pos hOdd hq.le hu hL (by omega)
  rw [hFilter,card_filter_add_card_filter_not,Nat.card_Ico]
  omega

/-- A low offset adds no carry, so the same pairing holds at the original endpoints. -/
theorem reflected_endpoint_valuations {p e i q s : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hOdd : Odd p)
    (he : 0 < e) (hi : 2*i < p) (hq : q < p^s) (hu : ¬p ∣ q) :
    padicValNat p (p^e*q+i).centralBinom +
      padicValNat p (p^e*(p^s-q)+i).centralBinom = s := by
  simpa only [← Nat.factorization_def _ hp,
    Erdos396PrimePowerBlocks.central_binomial_small_offset hp he hi] using
    (reflected_cofactor_valuations hp hp3 hOdd hq hu)

#print axioms complementary_carries
#print axioms reflected_cofactor_valuations
#print axioms reflected_endpoint_valuations

end Erdos396ReflectedCarries
