import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic

/-! Exact Kummer supply after dropping a low block without carries. -/

namespace Erdos396SquareRows

def carrySlots (p n b : ℕ) : Finset ℕ :=
  (Finset.Ico 1 b).filter (fun j => p ^ j ≤ n % p ^ j + n % p ^ j)

theorem val_eq_card {p n b : ℕ} (hp : p.Prime) (hb : b ≠ 0) (hbound : n + n < p ^ b) :
    n.centralBinom.factorization p = (carrySlots p n b).card := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  exact Nat.factorization_choose' hp (Nat.log_lt_of_lt_pow' hb hbound)

theorem mul_add_remainder {A B x i : ℕ} (hB : 0 < B) (hi : i < A) :
    (A * x + i) % (A * B) = A * (x % B) + i := by
  have hr : A * (x % B) + i < A * B := by
    have h := Nat.mul_le_mul_left A (Nat.succ_le_of_lt (Nat.mod_lt x hB))
    rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at h
    omega
  have split : A * x + i = A * (x % B) + i + (A * B) * (x / B) := by
    calc
      A * x + i = A * (x % B + B * (x / B)) + i := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

private theorem scaled_compare {A B R i : ℕ} (hi : i + i < A) :
    A * B ≤ (A * R + i) + (A * R + i) ↔ B ≤ R + R := by
  constructor
  · intro h
    by_contra! h'
    have hstep := Nat.mul_le_mul_left A (show R + R + 1 ≤ B by omega)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hstep
    omega
  · intro h
    have hstep := Nat.mul_le_mul_left A h
    rw [Nat.mul_add] at hstep
    omega

theorem shifted_carry_iff {p x i t j : ℕ} (hp : p.Prime) (ht : 1 ≤ t)
    (hi : i + i < p) :
    p ^ (t + j) ≤ (p ^ t * x + i) % p ^ (t + j) + (p ^ t * x + i) % p ^ (t + j) ↔
      p ^ j ≤ x % p ^ j + x % p ^ j := by
  have ht' : p ≤ p ^ t := by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos ht
  rw [pow_add, mul_add_remainder (pow_pos hp.pos _) (by omega)]
  exact scaled_compare (hi.trans_le ht')

private theorem no_low_carry {p x i t j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) (hjt : j ≤ t)
    (hi : i + i < p) :
    ¬ p ^ j ≤ (p ^ t * x + i) % p ^ j + (p ^ t * x + i) % p ^ j := by
  have hpow : p ≤ p ^ j := by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hj
  have hi' : i < p ^ j := by omega
  have hd : p ^ j ∣ p ^ t * x := (pow_dvd_pow p hjt).trans (dvd_mul_right _ _)
  have hm : (p ^ t * x + i) % p ^ j = i := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hi']
  rw [hm]
  omega

/-- Adding the offset changes none of the carries above the split and adds
none below it when the doubled offset fits in one digit. -/
theorem drop_low_block {p x i t : ℕ} (hp : p.Prime) (ht : 1 ≤ t) (hi : i + i < p) :
    (p ^ t * x + i).centralBinom.factorization p = x.centralBinom.factorization p := by
  let b := (Nat.log p (x + x)).succ
  have b_ne : b ≠ 0 := Nat.succ_ne_zero _
  have xb : x + x < p ^ b := Nat.lt_pow_succ_log_self hp.one_lt _
  have scale : p ≤ p ^ t := by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos ht
  have nb : (p ^ t * x + i) + (p ^ t * x + i) < p ^ (t + b) := by
    rw [pow_add]
    have hh := Nat.mul_le_mul_left (p ^ t) (Nat.succ_le_of_lt xb)
    rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_add, Nat.mul_one] at hh
    omega
  have tb_ne : t + b ≠ 0 := by omega
  rw [val_eq_card hp tb_ne nb, val_eq_card hp b_ne xb]
  symm
  refine Finset.card_bij (fun j _ => t + j) ?_ ?_ ?_
  · intro j hj
    obtain ⟨hjRange, hjCarry⟩ := Finset.mem_filter.mp hj
    obtain ⟨hjlo, hjhi⟩ := Finset.mem_Ico.mp hjRange
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
      (shifted_carry_iff hp ht hi).mpr hjCarry⟩
  · intro j _ l _ heq
    omega
  · intro l hl
    obtain ⟨hlRange, hlCarry⟩ := Finset.mem_filter.mp hl
    obtain ⟨hllo, hlhi⟩ := Finset.mem_Ico.mp hlRange
    have late : t < l := by
      by_contra! early
      exact no_low_carry hp hllo early hi hlCarry
    let j := l - t
    have eq : t + j = l := by dsimp [j]; omega
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by dsimp [j]; omega,
      by dsimp [j]; omega⟩, ?_⟩, eq⟩
    exact (shifted_carry_iff hp ht hi).mp (eq.symm ▸ hlCarry)

theorem two_carries_iff {p x : ℕ} (hp : p.Prime) (hx : x + x < p ^ 3) :
    2 ≤ x.centralBinom.factorization p ↔ p ≤ x % p + x % p ∧ p ^ 2 ≤ x % p ^ 2 + x % p ^ 2 := by
  rw [val_eq_card hp (by decide : (3 : ℕ) ≠ 0) hx]
  unfold carrySlots
  rw [show Finset.Ico (1 : ℕ) 3 = {1, 2} by decide]
  by_cases h1 : p ≤ x % p + x % p <;>
    by_cases h2 : p ^ 2 ≤ x % p ^ 2 + x % p ^ 2 <;>
      simp [Finset.filter_insert, Finset.filter_singleton, h1, h2]

theorem one_carry_at {p n j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (carry : p ^ j ≤ n % p ^ j + n % p ^ j) : p ∣ n.centralBinom := by
  have hj_le := le_trans carry (Nat.add_le_add (Nat.mod_le _ _) (Nat.mod_le _ _))
  have log_bound := Nat.le_log_of_pow_le hp.one_lt hj_le
  let b := (Nat.log p (n + n)).succ
  have b_ne : b ≠ 0 := Nat.succ_ne_zero _
  have h := val_eq_card hp b_ne (Nat.lt_pow_succ_log_self hp.one_lt (n+n))
  have hm : j ∈ carrySlots p n b :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, by dsimp [b]; omega⟩, carry⟩
  have positive : 0 < (carrySlots p n b).card := Finset.card_pos.mpr ⟨j, hm⟩
  exact Nat.dvd_of_factorization_pos (by rw [h]; omega)

#print axioms drop_low_block
#print axioms two_carries_iff
#print axioms one_carry_at

end Erdos396SquareRows
