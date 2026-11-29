import SourceOrder
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Arbitrarily large local examples of the surviving non-5 source pattern. -/

namespace Erdos1052EvenLayer

private theorem binary_half_power {p : ℕ} (hp : p.Prime) (hp8 : p%8=5) :
    p ∣ 2^(p/2)+1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 < p := by omega
  have hCast : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    intro h
    have hLe := Nat.le_of_dvd (by decide : 0 < (2:ℕ))
      ((ZMod.natCast_eq_zero_iff 2 p).mp h)
    omega
  have hNS : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)]
    omega
  have hNot : (2 : ZMod p)^(p/2) ≠ 1 :=
    fun h => hNS ((ZMod.euler_criterion p hCast).mpr h)
  have hSq : ((2 : ZMod p)^(p/2))^2 = (1 : ZMod p)^2 := by
    rw [one_pow, ← pow_mul, show (p/2)*2=p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hCast
  apply dvd_pow_add_one_iff.mpr
  exact (eq_or_eq_neg_of_sq_eq_sq _ _ hSq).resolve_left hNot

private theorem arbitrarily_large_even_supplier {p : ℕ} (hp : p.Prime)
    (hp8 : p%8=5) (hp3 : p%3=2) (B : ℕ) :
    ∃ q > B, q.Prime ∧ q%3=2 ∧ p ∣ q^2+1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hSquare : IsSquare (-1 : ZMod p) :=
    ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hSquare
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide)] at hr
    exact neg_ne_zero.mpr one_ne_zero hr
  let b := if r.val%3=0 then r.val+p else if r.val%3=1 then r.val+2*p else r.val
  have hb3 : b%3=2 := by
    have hCases : r.val%3=0 ∨ r.val%3=1 ∨ r.val%3=2 := by omega
    rcases hCases with h | h | h
    · simp [b,h,Nat.add_mod,hp3]
    · simp [b,h,Nat.add_mod,Nat.mul_mod,hp3]
    · simp [b,h]
  have hbCast : (b : ZMod p)=r := by
    unfold b
    split_ifs <;> simp
  have hbP : b.Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    exact hr0 (hbCast.symm.trans ((ZMod.natCast_eq_zero_iff b p).mpr h))
  have hb3Cop : b.Coprime 3 := by
    apply Nat.Coprime.symm
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    rw [Nat.dvd_iff_mod_eq_zero,hb3]
    decide
  have hM0 : 3*p ≠ 0 := by have := hp.pos; omega
  obtain ⟨q,hqB,hq,hEq⟩ := Nat.forall_exists_prime_gt_and_modEq B hM0
    (Nat.coprime_mul_iff_right.mpr ⟨hb3Cop,hbP⟩)
  have hq3 : q%3=2 :=
    (show q%3=b%3 from hEq.of_dvd (dvd_mul_right 3 p)).trans hb3
  have hqCast : (q : ZMod p)=r :=
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr
      (hEq.of_dvd (dvd_mul_left p 3))).trans hbCast
  exact ⟨q,hqB,hq,hq3,dvd_pow_add_one_iff.mpr (by rw [hqCast]; exact hr.symm)⟩

/-- The residue and order filters still allow unbounded target primes
with an even-exponent supplier. This is a local construction. -/
theorem unbounded_local_even_sources (B : ℕ) :
    ∃ p > B, p.Prime ∧ p%8=5 ∧ p%3=2 ∧ p%5=3 ∧
      ∃ a : ℕ, a%4=2 ∧ p ∣ 2^a+1 ∧
        ∃ q > p, q.Prime ∧ q%3=2 ∧ p ∣ q^2+1 ∧ ¬ IsSquare (q : ZMod p) := by
  obtain ⟨p,hpB,hp,hpCong⟩ := Nat.forall_exists_prime_gt_and_modEq B
    (by decide : (120:ℕ) ≠ 0) (by decide : Nat.Coprime 53 120)
  have hp8 : p%8=5 := hpCong.of_dvd (by decide : 8 ∣ 120)
  have hp3 : p%3=2 := hpCong.of_dvd (by decide : 3 ∣ 120)
  have hp5 : p%5=3 := hpCong.of_dvd (by decide : 5 ∣ 120)
  obtain ⟨q,hqB,hq,hq3,hqD⟩ := arbitrarily_large_even_supplier hp hp8 hp3 p
  exact ⟨p,hpB,hp,hp8,hp3,hp5,p/2,by omega,binary_half_power hp hp8,
    q,hqB,hq,hq3,hqD,(even_source_nonsquare hp hp8 (by decide) (by decide) hqD).2⟩

#print axioms Erdos1052EvenLayer.unbounded_local_even_sources

end Erdos1052EvenLayer
