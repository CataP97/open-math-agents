import QuotientCaps

/-! Two solutions with the same repeated odd part have rigid exponent divisibility. -/

namespace Erdos1052ExponentAntichain

open Finset

private theorem exponent_gt {a p k : ℕ} (hLow : 2 ^ a < p) (hPow : p + 1 = 2 ^ k) :
    a < k := by
  by_contra! h
  have hle := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
  rw [← hPow] at hle
  omega

private theorem terminal_exponent_odd {p k : ℕ} (hp : p.Prime) (h3 : 3 < p)
    (hPow : p + 1 = 2 ^ k) : Odd k :=
  (mersenne_exponent_prime hp hPow).odd_of_ne_two (by
    intro h
    rw [h] at hPow
    norm_num at hPow
    omega)

private theorem terminal_lower {a k p t : ℕ} (hPow : p + 1 = 2 ^ k) (hle : a + t ≤ k) :
    2 ^ t * 2 ^ a - 1 ≤ p := by
  have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hle
  rw [pow_add, ← hPow, Nat.mul_comm] at h
  omega

private theorem weighted_terminal_bound {P : Finset ℕ} {r L : ℕ} {β : ℕ → ℚ}
    (hr : r ∈ terminals P) (hL : 4 ≤ L)
    (hmin : ∀ p ∈ (terminals P).erase r, L ≤ p)
    (hspace : ∀ p ∈ terminals P, ∀ q ∈ terminals P, p < q → 4 * p + 3 ≤ q)
    (hβr : 0 ≤ β r) (hβ : ∀ p ∈ (terminals P).erase r, 0 ≤ β p ∧ β p ≤ B p)
    (hAb : abundance P ≤ ∏ p ∈ terminals P, β p) :
    abundance P ≤ β r * tail L := by
  classical
  have hProd := prod_le_prod (fun p hp => (hβ p hp).1) (fun p hp => (hβ p hp).2)
  have hTail := terminal_product_bound _ L hL hmin
    (fun p hp q hq => hspace p (mem_of_mem_erase hp) q (mem_of_mem_erase hq))
  rw [← mul_prod_erase _ β hr] at hAb
  exact hAb.trans (mul_le_mul_of_nonneg_left (hProd.trans hTail) hβr)

private theorem weight_with_cap {s d : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (he : s * (∏ p ∈ P, (p + 1)) = 2 ^ d * ∏ p ∈ P, p)
    (hn3 : 3 ∉ P) {r : ℕ} (hr : r ∈ P) (hm : r % 3 = 1)
    (hn : 2 * r - 1 ∉ P) :
    ∃ β : ℕ → ℚ, β r = capped r ∧
      (∀ p ≠ r, β p = B p) ∧
      (∀ p ∈ P, weight p ≤ β p ∧ β p ≤ B p) ∧
      (∀ p ∈ P, ∀ q ∈ P, q ∣ p + 1 → weight q * β p ≤ β q) := by
  let β : ℕ → ℚ := fun p => if p = r then capped r else B p
  have hβr : β r = capped r := by simp [β]
  have hβother : ∀ p ≠ r, β p = B p := by intro p hp; simp [β, hp]
  have hBounds : ∀ p ∈ P, weight p ≤ β p ∧ β p ≤ B p := by
    intro p hp
    by_cases eq : p = r
    · subst p
      rw [hβr]
      exact cap_bounds (hP r hr).1.two_le
    · rw [hβother p eq]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  refine ⟨β, hβr, hβother, hBounds, ?_⟩
  intro p hp q hq hdiv
  refine (mul_le_mul_of_nonneg_left (hBounds p hp).2 (weight_nonneg q)).trans ?_
  by_cases eq : q = r
  · subst q
    rw [hβr]
    exact cap_step (hP r hr).1.two_le (large_parent_of_no_double hP he hn3 hr hm hn hp hdiv)
  · rw [hβother q eq]
    exact standard_weight_step (hP p hp) (hP q hq) hdiv

set_option maxHeartbeats 800000 in
/-- A squarefree quotient with the needed abundance forces a Mersenne prime and its
    first parent. If the next possible Mersenne prime is absent, it also forces the
    next parent. -/
theorem quotient_forces_chain {a s d : ℕ} {P : Finset ℕ} (ha : 5 ≤ a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (he : s * (∏ p ∈ P, (p + 1)) = 2 ^ d * ∏ p ∈ P, p)
    (hLow : ∀ p ∈ P, 2 ^ a < p)
    (hRatio : ((2 : ℚ) ^ a) ^ 2 / (((2 : ℚ) ^ a) ^ 2 - (2 : ℚ) ^ a + 1) ≤ abundance P) :
    Even a ∧ (a + 1).Prime ∧
      2 ^ (a + 1) - 1 ∈ P ∧ 2 ^ (a + 2) - 3 ∈ P ∧
      (2 ^ (a + 3) - 1 ∉ P → 2 ^ (a + 3) - 7 ∈ P) := by
  classical
  let x : ℕ := 2 ^ a
  let r : ℕ := 2 * x - 1
  let t : ℕ := 2 * r - 1
  have hx : 32 ≤ x := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have hr' : r = 2 ^ (a + 1) - 1 := by dsimp [r, x]; rw [pow_succ, Nat.mul_comm]
  have hrPow : r + 1 = 2 ^ (a + 1) := by rw [pow_succ]; dsimp [r]; omega
  have ht' : t = 2 ^ (a + 2) - 3 := by
    dsimp [t, r, x]
    rw [pow_add]
    norm_num
    omega
  have hnext' : 2 * t - 1 = 2 ^ (a + 3) - 7 := by
    dsimp [t, r, x]
    rw [pow_add]
    norm_num
    omega
  have hRatio' : (x : ℚ) ^ 2 / ((x : ℚ) ^ 2 - x + 1) ≤ abundance P := by
    simpa [x, Nat.cast_pow] using hRatio
  have hLarge : ∀ p ∈ P, 3 < p := fun p hp => lt_of_lt_of_le (by decide : 3 < 32)
    (hx.trans (hLow p hp).le)
  have hn3 : 3 ∉ P := fun h => (lt_irrefl 3) (hLarge 3 h)
  have hspace := terminal_spacing (fun p hp => (hP p hp).1) hLarge
  have hRoot : r ∈ terminals P := by
    by_contra hAbsent
    have hMin : ∀ p ∈ terminals P, 4 * x - 1 ≤ p := by
      intro p hp
      obtain ⟨hpP, k, hk⟩ := mem_terminals.mp hp
      have hgt := exponent_gt (hLow p hpP) hk
      have hne : k ≠ a + 1 := by
        intro eq
        rw [eq, ← hrPow] at hk
        exact hAbsent (by rwa [show p = r by omega] at hp)
      exact terminal_lower (t := 2) hk (by omega)
    have hAb := terminal_abundance hP he B (fun p hp => one_add_le_B (hP p hp).1.two_le)
      (fun p hp q hq hd => standard_weight_step (hP p hp) (hP q hq) hd)
    exact (not_le_of_gt (tail_lt_lower hx))
      (hRatio'.trans (hAb.trans (terminal_product_bound _ _ (by omega) hMin hspace)))
  have hrP := (mem_terminals.mp hRoot).1
  have hA := mersenne_exponent_prime (hP r hrP).1 hrPow
  have hOdd := terminal_exponent_odd (hP r hrP).1 (hLarge r hrP) hrPow
  have haEven : Even a := by
    obtain ⟨j, hj⟩ := hOdd
    exact ⟨j, by omega⟩
  have hrMod := mersenne_mod_three hOdd hrPow
  have hClose : t ∈ P := by
    by_contra hAbsent
    obtain ⟨β, hβr, hOther, hBounds, hStep⟩ := weight_with_cap hP he hn3 hrP hrMod hAbsent
    have hMin : ∀ p ∈ (terminals P).erase r, 8 * x - 1 ≤ p := by
      intro p hp
      obtain ⟨hpP, k, hk⟩ := mem_terminals.mp (mem_of_mem_erase hp)
      have hkOdd := terminal_exponent_odd (hP p hpP).1 (hLarge p hpP) hk
      have hgt := exponent_gt (hLow p hpP) hk
      have hne : k ≠ a + 1 := by
        intro eq
        rw [eq, ← hrPow] at hk
        exact (ne_of_mem_erase hp) (by omega)
      obtain ⟨i, hi⟩ := hkOdd
      obtain ⟨j, hj⟩ := haEven
      exact terminal_lower (t := 3) hk (by omega)
    have hAb := terminal_abundance hP he β (fun p hp => (hBounds p hp).1) hStep
    have hU := weighted_terminal_bound hRoot (L := 8 * x - 1) (by omega) hMin hspace
      ((weight_nonneg r).trans (hBounds r hrP).1)
      (fun p hp => by
        have hpP := (mem_terminals.mp (mem_of_mem_erase hp)).1
        exact ⟨(weight_nonneg p).trans (hBounds p hpP).1, (hBounds p hpP).2⟩) hAb
    rw [hβr] at hU
    exact (not_le_of_gt (cap_tail_lt_lower hx)) (hRatio'.trans hU)
  refine ⟨haEven, hA, hr' ▸ hrP, ht' ▸ hClose, ?_⟩
  intro hAbsent
  by_contra hMissing
  have htMod : t % 3 = 1 := by dsimp [t]; omega
  have hMissing' : 2 * t - 1 ∉ P := by rwa [hnext']
  obtain ⟨β, hβt, hOther, hBounds, hStep⟩ := weight_with_cap hP he hn3 hClose htMod hMissing'
  have hrt : r < t := by dsimp [t, r]; omega
  have hDiv : r ∣ t + 1 := by dsimp [t]; rw [Nat.sub_add_cancel (by dsimp [r]; omega)]; exact dvd_mul_left _ _
  let γ : ℕ → ℚ := fun p => if p = r then weight r * β t else β p
  have hγr : γ r = weight r * β t := by simp [γ]
  have hγOther : ∀ p ≠ r, γ p = β p := by intro p hp; simp [γ, hp]
  have hβt1 : 1 ≤ β t := by
    have h0 : (0 : ℚ) ≤ 1 / (t : ℚ) := by positivity
    exact (show (1 : ℚ) ≤ weight t by unfold weight; linarith).trans (hBounds t hClose).1
  have hγBounds : ∀ p ∈ P, weight p ≤ γ p ∧ γ p ≤ β p := by
    intro p hp
    by_cases h : p = r
    · subst p
      rw [hγr]
      exact ⟨le_mul_of_one_le_right (weight_nonneg r) hβt1, hStep t hClose r hrP hDiv⟩
    · rw [hγOther p h]
      exact ⟨(hBounds p hp).1, le_rfl⟩
  have hγStep : ∀ p ∈ P, ∀ q ∈ P, q ∣ p + 1 → weight q * γ p ≤ γ q := by
    intro p hp q hq hd
    by_cases eq : q = r
    · subst q
      have eqp := quotient_parent_unique hP he (hP r hrP).1 (hP r hrP).2 hp hClose hd hDiv
      subst p
      rw [hγr, hγOther t hrt.ne']
    · rw [hγOther q eq]
      exact (mul_le_mul_of_nonneg_left (hγBounds p hp).2 (weight_nonneg q)).trans
        (hStep p hp q hq hd)
  have hMin : ∀ p ∈ (terminals P).erase r, 32 * x - 1 ≤ p := by
    intro p hp
    obtain ⟨hpP, k, hk⟩ := mem_terminals.mp (mem_of_mem_erase hp)
    have ho := terminal_exponent_odd (hP p hpP).1 (hLarge p hpP) hk
    have hgt := exponent_gt (hLow p hpP) hk
    have hne : k ≠ a + 1 := by
      intro eq
      rw [eq, ← hrPow] at hk
      exact (ne_of_mem_erase hp) (by omega)
    have hne' : k ≠ a + 3 := by
      intro eq
      rw [eq] at hk
      exact hAbsent (by rwa [show 2 ^ (a + 3) - 1 = p by omega])
    obtain ⟨i, hi⟩ := ho
    obtain ⟨j, hj⟩ := haEven
    exact terminal_lower (t := 5) hk (by omega)
  have hAb := terminal_abundance hP he γ (fun p hp => (hγBounds p hp).1) hγStep
  have hU := weighted_terminal_bound hRoot (L := 32 * x - 1) (by omega) hMin hspace
    ((weight_nonneg r).trans (hγBounds r hrP).1)
    (fun p hp => by
      have hpP := (mem_terminals.mp (mem_of_mem_erase hp)).1
      exact ⟨(weight_nonneg p).trans (hγBounds p hpP).1,
        (hγBounds p hpP).2.trans (hBounds p hpP).2⟩) hAb
  rw [hγr, hβt, show t = 4 * x - 3 by dsimp [t, r]; omega] at hU
  exact (not_le_of_gt (second_cap_tail_lt_lower hx)) (hRatio'.trans hU)

/-- If a larger exponent is an odd multiple of a smaller exponent, the smaller one
    is even and the new simple support contains the stated Mersenne chain. -/
theorem odd_multiple_forces_chain {c C a b : ℕ} {S T : Finset ℕ} (hc : 0 < c)
    (ha : 5 ≤ a) (hgt : a < b)
    (hS : OddSupport c S) (hT : OddSupport c T)
    (hA : Balance c C a S) (hB : Balance c C b T)
    (hMul : ∃ k : ℕ, Odd k ∧ b = a * k) :
    S ⊆ T ∧ Even a ∧ (a + 1).Prime ∧
      2 ^ (a + 1) - 1 ∈ T \ S ∧ 2 ^ (a + 2) - 3 ∈ T \ S ∧
      (2 ^ (a + 3) - 1 ∉ T \ S → 2 ^ (a + 3) - 7 ∈ T \ S) := by
  obtain ⟨k, hk, rfl⟩ := hMul
  have hk3 : 3 ≤ k := by
    by_contra! h
    obtain ⟨j, hj⟩ := hk
    have hk1 : k = 1 := by omega
    simp [hk1] at hgt
  have hSeed : (2 ^ a + 1 : ℕ) ∣ 2 ^ (a * k) + 1 := by
    rw [pow_mul]
    simpa using hk.nat_add_dvd_pow_add_pow (2 ^ a) 1
  have hST := support_mono hS hT hA hB hSeed
  obtain ⟨s, hs⟩ := hSeed
  have hd : a * k = a + (a * k - a) := by omega
  have hbig : 3 * a ≤ a * k := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left a hk3
  have hQ := quotient_balance hc hS hA hB hST hd hs
  have hP : ∀ p ∈ T \ S, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨(hT p (mem_sdiff.mp hp).1).1, (hT p (mem_sdiff.mp hp).1).2.1⟩
  have hE := quotient_abundance (fun p hp => (hP p hp).1.pos) hd hs hQ
  exact ⟨hST, quotient_forces_chain ha hP hQ
    (fun p hp => new_prime_lower hE hp (hP p hp).1.pos)
    (quotient_abundance_lower hbig hE)⟩

#print axioms Erdos1052ExponentAntichain.quotient_forces_chain
#print axioms Erdos1052ExponentAntichain.odd_multiple_forces_chain

end Erdos1052ExponentAntichain
