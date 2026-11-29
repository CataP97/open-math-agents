import ChainSieve

/-! Constant-jump linear families with no obstruction at any prime. -/

namespace Erdos1052ChainResidues

open Function

theorem large_prime_jump_mod_ne_one {p t : ℕ} [hp : Fact p.Prime]
    (ht : t.Prime) (hPt : p < t) : (2 : ZMod p)^t ≠ 1 := by
  by_cases hTwo : p=2
  · subst p
    have hZero : (2 : ZMod 2)=0 := by
      simpa only [Nat.cast_ofNat] using (ZMod.natCast_self 2)
    rw [hZero,zero_pow ht.ne_zero]
    exact zero_ne_one
  · have hpLarge : 2 < p := by have := hp.out.two_le; omega
    have hTwoVal : (2 : ZMod p).val=2 := ZMod.val_natCast_of_lt hpLarge
    have hOneVal : (1 : ZMod p).val=1 := by
      simpa only [Nat.cast_one] using (ZMod.val_natCast_of_lt hp.out.one_lt)
    have hNotZero : (2 : ZMod p) ≠ 0 := by
      intro hz
      have h := congrArg ZMod.val hz
      rw [hTwoVal,ZMod.val_zero] at h
      omega
    have hNotOne : (2 : ZMod p) ≠ 1 := by
      intro ho
      have h := congrArg ZMod.val ho
      rw [hTwoVal,hOneVal] at h
      omega
    intro hEq
    have hDvdT := orderOf_dvd_of_pow_eq_one hEq
    have hDvdP := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hNotZero)
    rcases (Nat.dvd_prime ht).mp hDvdT with hOne | hT
    · exact hNotOne (orderOf_eq_one_iff.mp hOne)
    · rw [hT] at hDvdP
      have h := Nat.le_of_dvd (by omega : 0 < p-1) hDvdP
      omega

/-- Every length has a constant exceptional jump whose associated
integer linear forms are locally admissible at all primes. -/
theorem exists_admissible_fixed_jump (length : ℕ) :
    ∃ t : ℕ, 5 ≤ t ∧ ¬5 ∣ t ∧
      ∀ p : ℕ, p.Prime → ∃ x : ℤ, ∀ j < length,
        ¬ (p : ℤ) ∣ (jump (2^t : ℤ))^[j] x := by
  obtain ⟨t,hBound,ht⟩ := Nat.exists_infinite_primes (max (length+1) 7)
  have hLen : length < t := (le_max_left (length+1) 7).trans hBound
  have hSeven : 7 ≤ t := (le_max_right (length+1) 7).trans hBound
  have hNoFive : ¬5 ∣ t := by
    intro hDvd
    have h := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) ht).mp hDvd
    omega
  refine ⟨t,by omega,hNoFive,?_⟩
  intro p hp
  let _ : Fact p.Prime := ⟨hp⟩
  have hLocal : (2 : ZMod p)^t ≠ 1 ∨ length < p := by
    by_cases hP : p ≤ length
    · exact Or.inl (large_prime_jump_mod_ne_one ht (hP.trans_lt hLen))
    · exact Or.inr (by omega)
  obtain ⟨x,hx⟩ := (local_admissibility ((2 : ZMod p)^t) length).mpr hLocal
  refine ⟨(x.val : ℤ),?_⟩
  intro j hj hDvd
  have hZero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hDvd
  rw [int_cast_iterate] at hZero
  exact hx j hj (by simpa only [Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,
    ZMod.natCast_zmod_val] using hZero)

#print axioms large_prime_jump_mod_ne_one
#print axioms exists_admissible_fixed_jump

end Erdos1052ChainResidues
