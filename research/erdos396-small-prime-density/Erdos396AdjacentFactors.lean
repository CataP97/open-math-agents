import Erdos396PrimePowerBlocks
import Mathlib.Tactic.Ring

/-! A large prime in an adjacent even-odd factor pair has a carry in the
cofactor after the small offset is removed. -/

namespace Erdos396AdjacentFactors

open Finset
open Erdos396PrimePowerBlocks (prime_power_cofactor_test)

private theorem first_digit_supplies {p m : ℕ} (hp : p.Prime) (h : p ≤ 2*(m%p)) :
    p ∣ m.centralBinom := by
  let b := Nat.log p (m+m)+2
  have hb : Nat.log p (m+m) < b := by dsimp [b]; omega
  rw [hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero _),
    Nat.centralBinom_eq_two_mul_choose, two_mul m, Nat.factorization_choose' hp hb]
  apply Nat.succ_le_of_lt
  apply card_pos.mpr
  refine ⟨1,mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,by dsimp [b]; omega⟩,?_⟩⟩
  simpa only [pow_one,← two_mul] using h

private theorem carry_from_even_factor {p a b d k : ℕ} (hp : p.Prime)
    (hBalance : 2*a = b+d) (hSize : d*(2*a) < p^2)
    (hA : a = p*k) (hk : 0 < k) (hd : 0 < d) :
    p ≤ 2*((k*b)%p) := by
  have hMul : p*(2*(k*d)) < p*p := calc
    _ = d*(2*a) := by rw [hA]; ring
    _ < p^2 := hSize
    _ = p*p := pow_two p
  have hDsmall := (Nat.mul_lt_mul_left hp.pos).mp hMul
  have hDpos := Nat.mul_pos hk hd
  have hSetup : k*b+k*d = p*(2*k*k) := calc
    _ = k*(b+d) := by ring
    _ = _ := by rw [← hBalance,hA]; ring
  have hMod : k*b+k*d ≡ (p-k*d)+k*d [MOD p] := by
    rw [hSetup,Nat.sub_add_cancel (by omega : k*d ≤ p)]
    change (p*(2*k*k))%p = p%p
    simp
  have hRem : (k*b)%p = (p-k*d)%p := Nat.ModEq.add_right_cancel' (k*d) hMod
  rw [Nat.mod_eq_of_lt (by omega : p-k*d < p)] at hRem
  omega

private theorem carry_from_odd_factor {p a b d k : ℕ} (hp : p.Prime)
    (hBalance : 2*a = b+d) (hSize : d*(2*a) < p^2) (hBodd : Odd b)
    (hB : b = p*k) (hk : 0 < k) (hd : 0 < d) :
    p ≤ 2*((a*k)%p) := by
  have hMul : p*(d*k) < p*p := calc
    _ = d*b := by rw [hB]; ring
    _ ≤ d*(2*a) := Nat.mul_le_mul_left _ (by omega)
    _ < p^2 := hSize
    _ = p*p := pow_two p
  have hDsmall := (Nat.mul_lt_mul_left hp.pos).mp hMul
  have hkOdd := (Nat.odd_mul.mp (hB ▸ hBodd)).2
  obtain ⟨j,hj⟩ := Nat.odd_mul.mpr ⟨hkOdd,hkOdd⟩
  have hSplit : 2*(a*k) = 2*(p*j)+(p+d*k) := calc
    _ = (2*a)*k := by ring
    _ = p*(k*k)+d*k := by rw [hBalance,hB]; ring
    _ = _ := by rw [hj]; ring
  have hm : a*k = p*j+(p+d*k)/2 := by omega
  have hLess : (p+d*k)/2 < p := by omega
  have hRem : (a*k)%p = (p+d*k)/2 := by
    rw [hm,Nat.add_mod]
    simp only [Nat.mul_mod,Nat.mod_self,zero_mul,Nat.zero_mod,zero_add,Nat.mod_mod]
    exact Nat.mod_eq_of_lt hLess
  have hPos := Nat.mul_pos hd hk
  omega

/-- Suppose the doubled factor (2a) exceeds the odd factor (b) by (d).
If (p^2>d(2a)), a prime divisor of (ab) occurs once and is supplied by
the central binomial coefficient at endpoint (ab+i) for (2i<p). -/
theorem adjacent_factors_supply {p a b d i : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hBalance : 2*a=b+d) (hOdd : Odd b) (hSize : d*(2*a) < p^2)
    (hi : 2*i < p) (hDiv : p ∣ a*b) :
    p ∣ (a*b+i).centralBinom ∧ ¬ p^2 ∣ a*b := by
  have hP : p ≤ 2*a := by
    rcases hp.dvd_mul.mp hDiv with hA | hB
    · have := Nat.le_of_dvd ha hA
      omega
    · have := Nat.le_of_dvd hb hB
      omega
  have hDLt : d < p := by
    apply (Nat.mul_lt_mul_left hp.pos).mp
    calc
      p*d = d*p := Nat.mul_comm _ _
      _ ≤ d*(2*a) := Nat.mul_le_mul_left _ hP
      _ < p^2 := hSize
      _ = p*p := pow_two p
  have hA2 : a < p^2 :=
    ((by omega : a ≤ 2*a).trans (Nat.le_mul_of_pos_left (2*a) hd)).trans_lt hSize
  have hB2 : b < p^2 :=
    ((by omega : b ≤ 2*a).trans (Nat.le_mul_of_pos_left (2*a) hd)).trans_lt hSize
  have hSeparation (hA : p ∣ a) (hB : p ∣ b) : False := by
    have hSum : p ∣ b+d := hBalance ▸ dvd_mul_of_dvd_right hA 2
    exact (hDLt.not_ge (Nat.le_of_dvd hd ((Nat.dvd_add_right hB).mp hSum)))
  have hSquare : ¬ p^2 ∣ a*b := by
    intro h
    rcases hp.dvd_mul.mp hDiv with hA | hB
    · have hCop := (hp.coprime_iff_not_dvd.mpr (hSeparation hA)).pow_left 2
      exact hA2.not_ge (Nat.le_of_dvd ha (hCop.dvd_of_dvd_mul_right h))
    · have hCop := (hp.coprime_iff_not_dvd.mpr (fun hA => hSeparation hA hB)).pow_left 2
      exact hB2.not_ge (Nat.le_of_dvd hb (hCop.dvd_of_dvd_mul_left h))
  refine ⟨?_,hSquare⟩
  have hTransfer (m : ℕ) (hm : a*b=p*m) (hc : p ≤ 2*(m%p)) :
      p ∣ (a*b+i).centralBinom := by
    have hS := prime_power_cofactor_test (m := m) (e := 1) hp (by decide) hi
    rw [hm]
    apply (by simpa only [pow_one] using hS :
      p ∣ (p*m+i).centralBinom ↔ p ∣ m.centralBinom).mpr
    exact first_digit_supplies hp hc
  rcases hp.dvd_mul.mp hDiv with ⟨k,hk⟩ | ⟨k,hk⟩
  · have hk0 : 0 < k := by
      apply Nat.pos_of_ne_zero
      intro h
      simp [h] at hk
      omega
    exact hTransfer (k*b) (by rw [hk]; ring) (carry_from_even_factor hp hBalance hSize hk hk0 hd)
  · have hk0 : 0 < k := by
      apply Nat.pos_of_ne_zero
      intro h
      simp [h] at hk
      omega
    exact hTransfer (a*k) (by rw [hk]; ring) (carry_from_odd_factor hp hBalance hSize hOdd hk hk0 hd)

#print axioms adjacent_factors_supply

end Erdos396AdjacentFactors
