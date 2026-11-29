import WitnessCertificate
import Mathlib.Tactic

/-! A prime divisor with zero carries excludes a whole interval of endpoints. -/

namespace Erdos396Interval

open Finset Erdos396Witness

private theorem factor_dvd {n i k : ℕ} (hi : i < k) :
    n - i ∣ n.descFactorial k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Nat.descFactorial_succ]
    by_cases h : i = k
    · subst i
      exact dvd_mul_right _ _
    · exact (ih (by omega)).mul_left _

private theorem no_wrap {p x i width : ℕ} (pp : 0 < p) (dx : p ∣ x) (ip : 0 < i)
    (short : width < p) : x % p^i + width < p^i := by
  have dp : p ∣ p^i := dvd_pow_self p ip.ne'
  have multiple : p ∣ p^i * (x / p^i) := dvd_mul_of_dvd_left dp _
  have remainder : p ∣ x % p^i := by
    rw [Nat.mod_eq_sub_mul_div]
    exact Nat.dvd_sub dx multiple
  have lt := Nat.mod_lt x (pow_pos pp i)
  have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub dp remainder)
  omega

private theorem mod_offset {x n q width : ℕ} (lo : x ≤ n) (hi : n ≤ x + width)
    (margin : x % q + width < q) : n % q = x % q + (n - x) := by
  have dl : n - x ≤ width := by omega
  have sum_lt := (Nat.add_le_add_left dl (x % q)).trans_lt margin
  have delta_lt := (Nat.le_add_left (n - x) (x % q)).trans_lt sum_lt
  calc
    _ = (x + (n - x)) % q := congrArg (fun t => t % q) (Nat.add_sub_of_le lo).symm
    _ = _ := by rw [Nat.add_mod, Nat.mod_eq_of_lt delta_lt, Nat.mod_eq_of_lt sum_lt]

/-- Every endpoint in the interval has zero carries under the common residue margin. -/
theorem zero_carries {x n p width levels : ℕ} (lo : x ≤ n) (hi : n ≤ x + width)
    (margin : ∀ i ∈ Ico 1 levels, 2 * (x % p^i + width) < p^i) :
    carryCount p n levels = 0 := by
  unfold carryCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i h
  obtain ⟨inside, violates⟩ := Finset.mem_filter.mp h
  have bound := margin i inside
  have offset_le : n - x ≤ width := by omega
  have leSum : x % p^i + (n - x) ≤ x % p^i + width := Nat.add_le_add_left offset_le _
  have wide_lt : x % p^i + width < p^i :=
    (show x % p^i + width ≤ 2 * (x % p^i + width) by omega).trans_lt bound
  rw [mod_offset lo hi wide_lt] at violates
  have strict := (Nat.mul_le_mul_left 2 leSum).trans_lt bound
  omega

/-- A prime divisor of the left point blocks every window covering that point. -/
theorem excludes {x n p width levels : ℕ} (xpos : 0 < x) (prime : p.Prime)
    (divides : p ∣ x) (upper : (x + width) + (x + width) < p^levels)
    (margin : ∀ i ∈ Ico 1 levels, 2 * (x % p^i + width) < p^i)
    (lo : x ≤ n) (hi : n ≤ x + width) :
    ¬ n.descFactorial (width + 1) ∣ n.centralBinom := by
  intro h
  have nd : p ∣ n - (n - x) := by
    simpa only [Nat.sub_sub_self lo] using divides
  have sub : p ∣ n.centralBinom := nd.trans ((factor_dvd (by omega)).trans h)
  have enough := (power_dvd_central_iff (e := 1) (by omega : 0 < n) prime
    (show n + n < p^levels by omega)).mp (by simpa using sub)
  rw [zero_carries lo hi margin] at enough
  omega


/-- Each carry indicator is nondecreasing within the short interval. -/
theorem carry_mono {p x n m width levels : ℕ} (pp : 0 < p) (dx : p ∣ x)
    (short : width < p) (lo : x ≤ n) (order : n ≤ m) (hi : m ≤ x + width) :
    carryCount p n levels ≤ carryCount p m levels := by
  unfold carryCount
  apply Finset.card_le_card
  intro i active
  obtain ⟨level, has⟩ := Finset.mem_filter.mp active
  have ip : 0 < i := (Finset.mem_Ico.mp level).1
  have margin := no_wrap pp dx ip short
  have nr := mod_offset lo (order.trans hi) margin
  have mr := mod_offset (lo.trans order) hi margin
  apply Finset.mem_filter.mpr
  refine ⟨level, ?_⟩
  rw [nr] at has
  rw [mr]
  omega

/-- A prime-power deficit at the right endpoint excludes every earlier endpoint in the window. -/
theorem right_endpoint_excludes {p x n width levels e : ℕ} (xp : 0 < x)
    (prime : p.Prime) (divides : p^e ∣ x) (short : width < p)
    (upper : (x + width) + (x + width) < p^levels)
    (deficit : carryCount p (x + width) levels < e)
    (lo : x ≤ n) (hi : n ≤ x + width) : ¬ n.descFactorial (width + 1) ∣ n.centralBinom := by
  have epos : 0 < e := by omega
  have pX := (dvd_pow_self p epos.ne').trans divides
  have budget := (carry_mono (levels := levels) prime.pos pX short lo hi le_rfl).trans_lt deficit
  intro h
  have at_offset : p^e ∣ n - (n - x) := by
    simpa only [Nat.sub_sub_self lo] using divides
  have term : n - (n - x) ∣ n.descFactorial (width + 1) := factor_dvd (by omega)
  have enough := (power_dvd_central_iff (e := e) (xp.trans_le lo) prime
    (show n + n < p^levels by omega)).mp (at_offset.trans (term.trans h))
  exact (not_le_of_gt budget) enough

end Erdos396Interval

#print axioms Erdos396Interval.zero_carries
#print axioms Erdos396Interval.excludes

#print axioms Erdos396Interval.carry_mono
#print axioms Erdos396Interval.right_endpoint_excludes
