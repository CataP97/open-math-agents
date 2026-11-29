import AdmissibleChains

/-! Length bounds for actual prime chains at primes dividing the multiplier minus one. -/

namespace Erdos1052ChainResidues

open Function

def natJump (A q : ℕ) : ℕ := A*q-1

theorem iterated_nat_jump_ge_two {A q : ℕ} (hA : 2 ≤ A) (hq : 2 ≤ q) (j : ℕ) :
    2 ≤ (natJump A)^[j] q := by
  induction j with
  | zero => exact hq
  | succ j ih =>
    rw [iterate_succ_apply']
    have hMultiply : A*2 ≤ A*((natJump A)^[j] q) := Nat.mul_le_mul_left _ ih
    dsimp [natJump]
    omega

theorem cast_nat_iterate {R : Type*} [CommRing R] {A q : ℕ} (hA : 2 ≤ A) (hq : 2 ≤ q)
    (j : ℕ) :
    (((natJump A)^[j] q : ℕ) : R) = (jump (A:R))^[j] (q:R) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hTerm := iterated_nat_jump_ge_two hA hq j
    have hMul : A*2 ≤ A*((natJump A)^[j] q) := Nat.mul_le_mul_left _ hTerm
    have hOne : 1 ≤ A*((natJump A)^[j] q) := by omega
    simp only [iterate_succ_apply',natJump,jump,Nat.cast_sub hOne,Nat.cast_mul,Nat.cast_one,ih]

/-- A chain of primes cannot pass a complete noninitial block of residues
at a prime where the multiplier reduces to one. -/
theorem prime_chain_length_le_divisor {A q L p : ℕ}
    (hA : 2 ≤ A) (hq : 2 ≤ q) (hp : p.Prime) (hd : p ∣ A-1)
    (hPrime : ∀ j < L, ((natJump A)^[j] q).Prime) : L ≤ p := by
  by_contra! hLen
  let _ : Fact p.Prime := ⟨hp⟩
  have hpA : p < A := by
    have := Nat.le_of_dvd (by omega : 0 < A-1) hd
    omega
  have hCast : (A : ZMod p)=1 := by
    obtain ⟨m,hm⟩ := hd
    rw [show A=p*m+1 by omega,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add,Nat.cast_one]
  let j := if q%p=0 then p else q%p
  have hjPos : 0 < j := by
    dsimp [j]
    split
    · exact hp.pos
    · omega
  have hjP : j ≤ p := by
    dsimp [j]
    split
    · exact le_rfl
    · exact (Nat.mod_lt q hp.pos).le
  have hCastIndex : (j : ZMod p)=(q : ZMod p) := by
    have hRem : (((q%p : ℕ) : ZMod p))=(q : ZMod p) := ZMod.natCast_mod q p
    by_cases h : q%p=0
    · rw [h,Nat.cast_zero] at hRem
      simp only [j,if_pos h,ZMod.natCast_self,hRem]
    · simp only [j,if_neg h,hRem]
  have hZero : (((natJump A)^[j] q : ℕ) : ZMod p)=0 := by
    rw [cast_nat_iterate hA hq,hCast,iterate_one,hCastIndex,sub_self]
  have hDiv : p ∣ (natJump A)^[j] q := (ZMod.natCast_eq_zero_iff _ _).mp hZero
  have hLarge : A ≤ (natJump A)^[j] q := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hjPos.ne'
    rw [hk,iterate_succ_apply']
    have hStep := Nat.mul_le_mul_left A (iterated_nat_jump_ge_two hA hq k)
    dsimp [natJump]
    omega
  have hEq := (Nat.prime_dvd_prime_iff_eq hp (hPrime j (hjP.trans_lt hLen))).mp hDiv
  omega

theorem prime_chain_length_le_multiplier_sub_one {A q L : ℕ}
    (hA : 3 ≤ A) (hq : 2 ≤ q) (hPrime : ∀ j < L, ((natJump A)^[j] q).Prime) :
    L ≤ A-1 := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show A-1 ≠ 1 by omega)
  exact (prime_chain_length_le_divisor (by omega) hq hp hd hPrime).trans
    (Nat.le_of_dvd (by omega) hd)

#print axioms cast_nat_iterate
#print axioms prime_chain_length_le_divisor

end Erdos1052ChainResidues
