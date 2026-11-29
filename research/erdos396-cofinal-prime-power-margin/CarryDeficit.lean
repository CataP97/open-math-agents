import Mathlib

/-! A cyclotomic row with a fourth-power size margin and a genuine carry deficit. -/

namespace Erdos396CyclotomicPowers

open Finset

private def exampleN : ℕ := 2176782335
private def support : Finset ℕ := {5,7,13,31,37,43,97}

private theorem support_certificate (q : ℕ) (hq : q∈support) :
    q.Prime ∧ ¬q^2∣exampleN ∧ q^4≤exampleN := by
  simp [support] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem large_size_margin_with_deficit :
    exampleN = 36^6-1 ∧ 6∣exampleN+1 ∧
    (∀ p : ℕ, p.Prime → p∣exampleN → (p^exampleN.factorization p)^4≤exampleN) ∧
    31∣exampleN ∧
    ((Ico 1 (2*exampleN+1)).filter (fun j => 31^j ≤ 2*(exampleN%31^j))).card = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel, ?_⟩
  · intro p hp hd
    have hN : ∏ q∈support, q = exampleN := by decide +kernel
    obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun q => q)).mp (hN.symm ▸ hd)
    obtain ⟨hprime,hsq,hfour⟩ := support_certificate q hq
    have hpq' := (Nat.prime_dvd_prime_iff_eq hp hprime).mp hpq
    subst q
    have hv : exampleN.factorization p ≤ 1 := by
      have hn : exampleN ≠ 0 := by decide +kernel
      have hn2 := mt (hp.pow_dvd_iff_le_factorization hn).mpr hsq
      omega
    have hpow : p^exampleN.factorization p ≤ p := by
      simpa only [pow_one] using (Nat.pow_le_pow_right hp.one_le hv)
    exact (Nat.pow_le_pow_left hpow 4).trans hfour
  · have small : ∀ j : Fin 7, ¬ (31^j.val ≤ 2*(exampleN%31^j.val)) := by decide +kernel
    have no_carry (j : ℕ) : ¬ (31^j ≤ 2*(exampleN%31^j)) := by
      intro h
      by_cases hj : j<7
      · exact small ⟨j,hj⟩ h
      · have hb : (31:ℕ)^7 ≤ 31^j := Nat.pow_le_pow_right (by decide) (by omega)
        have hm := Nat.mod_le exampleN (31^j)
        have hsize : 2*exampleN < 31^7 := by decide +kernel
        omega
    have hEmpty :
        (Ico 1 (2*exampleN+1)).filter (fun j => 31^j ≤ 2*(exampleN%31^j)) = ∅ := by
      ext j
      simp [no_carry]
    rw [hEmpty, card_empty]

#print axioms large_size_margin_with_deficit

end Erdos396CyclotomicPowers
