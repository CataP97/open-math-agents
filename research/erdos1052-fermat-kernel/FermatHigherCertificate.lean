import Erdos1052Pocklington

/-! Modular certificates for high-index Fermat factors. -/

namespace Erdos1052FermatHigher

open Erdos1052Pocklington

def TwoPartCertificate (p s a bits : ℕ) : Prop :=
  2 ≤ p ∧ 2^s ∣ p-1 ∧ p < (2^s)^2 ∧ p-1 < 2^bits ∧
    modularPow p a bits (p-1) = 1 ∧
    let r := modularPow p a bits ((p-1)/2)
    0 < r ∧ (r-1).Coprime p

instance (p s a bits : ℕ) : Decidable (TwoPartCertificate p s a bits) := by
  unfold TwoPartCertificate
  infer_instance

theorem prime_of_two_part_certificate {p s a bits : ℕ} (h : TwoPartCertificate p s a bits) :
    p.Prime := by
  obtain ⟨hp,hDiv,hSize,hBits,hResidue,hPos,hUnit⟩ := h
  refine prime_from_partial_factor_list (a : ZMod p) [(2,s)] hp
    (by simpa using hDiv) (by simpa using hSize) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst q
    exact Nat.prime_two
  · simpa only [Nat.cast_one] using pow_eq_of_modularPow hBits hResidue
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst q
    have hHalf := lt_of_le_of_lt (Nat.div_le_self (p-1) 2) hBits
    exact unit_of_coprime_residue (pow_eq_of_modularPow hHalf rfl) hPos hUnit

private theorem exponent_fits (m : ℕ) : (2:ℕ)^m < 2^(m+1) := by
  rw [pow_succ]
  have : 0 < (2:ℕ)^m := by positivity
  omega

theorem fermat_factor_of_residue {m p : ℕ} (hp : 1 ≤ p)
    (h : modularPow p 2 (m+1) (2^m) = p-1) : p ∣ 2^(2^m)+1 := by
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_one,
    pow_eq_of_modularPow (exponent_fits m) h,
    Nat.cast_sub hp,ZMod.natCast_self,Nat.cast_one,zero_sub,neg_add_cancel]

theorem square_not_fermat_factor_of_residue {m p : ℕ}
    (h : (modularPow (p^2) 2 (m+1) (2^m)+1) % (p^2) ≠ 0) :
    ¬p^2 ∣ 2^(2^m)+1 := by
  intro hd
  have hZero := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_add, Nat.cast_pow,Nat.cast_one,← cast_modularPow _ _ _ _ (exponent_fits m),
    ← Nat.cast_one (R := ZMod (p^2)), ← Nat.cast_add] at hZero
  exact h (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hZero))

#print axioms prime_of_two_part_certificate
#print axioms fermat_factor_of_residue
#print axioms square_not_fermat_factor_of_residue

end Erdos1052FermatHigher
