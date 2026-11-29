import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! Divisibility ranks and the finite seed for a seven-row Fibonacci window. -/

namespace Erdos396SevenSeed

theorem rank_dvd_iff {p r d : ℕ} (hr : 0 < r) (hstart : p ∣ Nat.fib r)
    (hmin : ∀ e : ℕ, 0 < e → p ∣ Nat.fib e → r ≤ e) :
    p ∣ Nat.fib d ↔ r ∣ d := by
  constructor
  · intro hd
    have hp : p ∣ Nat.fib (Nat.gcd r d) := by
      rw [Nat.fib_gcd]
      exact Nat.dvd_gcd hstart hd
    have hpos : 0 < Nat.gcd r d := Nat.gcd_pos_of_pos_left d hr
    have hrg : r = Nat.gcd r d := Nat.le_antisymm (hmin _ hpos hp) (Nat.gcd_le_left _ hr)
    exact hrg.symm ▸ Nat.gcd_dvd_right r d
  · intro hd
    exact hstart.trans (Nat.fib_dvd r d hd)

private theorem coprime_of_two_three_support {r v : ℕ}
    (hs : ∀ q : ℕ, q.Prime → q ∣ r → q = 2 ∨ q = 3)
    (h2 : ¬ 2 ∣ v) (h3 : ¬ 3 ∣ v) : r.Coprime v := by
  by_contra hc
  obtain ⟨q, hq, hqr, hqv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  rcases hs q hq hqr with rfl | rfl
  · exact h2 hqv
  · exact h3 hqv

/-- The residue 29 mod 72 fixes the exact powers of two and three
in the three indices, leaving ranks that divide 8 or 12. -/
theorem small_rank_shape {m r : ℕ} (hm : m % 72 = 29)
    (hs : ∀ q : ℕ, q.Prime → q ∣ r → q = 2 ∨ q = 3)
    (h : r ∣ 12*m ∨ r ∣ 2*(m-1) ∨ r ∣ 2*(m+1)) :
    r ∣ 8 ∨ r ∣ 12 := by
  rcases h with hmain | hleft | hright
  · have hc : r.Coprime m := coprime_of_two_three_support hs
      (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
      (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
    exact Or.inr (hc.dvd_of_dvd_mul_right hmain)
  · let v := (m-1)/4
    have hc : r.Coprime v := coprime_of_two_three_support hs
      (by dsimp only [v]; rw [Nat.dvd_iff_mod_eq_zero]; omega)
      (by dsimp only [v]; rw [Nat.dvd_iff_mod_eq_zero]; omega)
    have he : 2*(m-1) = 8*v := by dsimp only [v]; omega
    exact Or.inl (hc.dvd_of_dvd_mul_right (he ▸ hleft))
  · let v := (m+1)/6
    have hc : r.Coprime v := coprime_of_two_three_support hs
      (by dsimp only [v]; rw [Nat.dvd_iff_mod_eq_zero]; omega)
      (by dsimp only [v]; rw [Nat.dvd_iff_mod_eq_zero]; omega)
    have he : 2*(m+1) = 12*v := by dsimp only [v]; omega
    exact Or.inr (hc.dvd_of_dvd_mul_right (he ▸ hright))

private theorem prime_dvd_twelve {q : ℕ} (hq : q.Prime) (hd : q ∣ 12) : q = 2 ∨ q = 3 := by
  have hd' : q ∣ 2 ^ 2 * 3 := hd
  rcases hq.dvd_mul.mp hd' with h2 | h3
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3)

private theorem prime_of_fib_twelve {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.fib 12) :
    p = 2 ∨ p = 3 := by
  have hnat : Nat.fib 12 = 2 ^ 4 * 3 ^ 2 := by decide
  rw [hnat] at hd
  rcases hp.dvd_mul.mp hd with h2 | h3
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3))

private theorem prime_of_fib_eight {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.fib 8) :
    p = 3 ∨ p = 7 := by
  have hnat : Nat.fib 8 = 3 * 7 := by decide
  rw [hnat] at hd
  rcases hp.dvd_mul.mp hd with h3 | h7
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7)).mp h7)

/-- A prime of positive rank below the sieve cutoff can only be
2, 3, or 7 if its rank divides one of the three relevant indices.
The separate multiplier five in the row identities adds the fourth seed. -/
theorem rank_seed_transfer {m p r B : ℕ} (hm : m % 72 = 29) (hp : p.Prime)
    (hr : 0 < r) (hrB : r ≤ B)
    (hrough : ∀ q : ℕ, q.Prime → 3 < q → q ≤ B → ¬q ∣ (m-1)*m*(m+1))
    (hindex : r ∣ 12*m ∨ r ∣ 2*(m-1) ∨ r ∣ 2*(m+1))
    (hrank : ∀ d : ℕ, r ∣ d → p ∣ Nat.fib d) :
    p = 2 ∨ p = 3 ∨ p = 7 := by
  have hs : ∀ q : ℕ, q.Prime → q ∣ r → q = 2 ∨ q = 3 := by
    intro q hq hqr
    by_contra hnot
    have hq3 : 3 < q := by have := hq.two_le; omega
    have hqB : q ≤ B := (Nat.le_of_dvd hr hqr).trans hrB
    have hq2 : ¬ q ∣ 2 := fun hd ↦ hnot (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd))
    have hq12 : ¬ q ∣ 12 := fun hd ↦ hnot (prime_dvd_twelve hq hd)
    apply hrough q hq hq3 hqB
    rcases hindex with hmain | hleft | hright
    · exact hq.dvd_mul.mpr (Or.inl (hq.dvd_mul.mpr (Or.inr
        ((hq.dvd_mul.mp (hqr.trans hmain)).resolve_left hq12))))
    · exact hq.dvd_mul.mpr (Or.inl (hq.dvd_mul.mpr (Or.inl
        ((hq.dvd_mul.mp (hqr.trans hleft)).resolve_left hq2))))
    · exact hq.dvd_mul.mpr (Or.inr ((hq.dvd_mul.mp (hqr.trans hright)).resolve_left hq2))
  rcases small_rank_shape hm hs hindex with h8 | h12
  · rcases prime_of_fib_eight hp (hrank 8 h8) with h3 | h7
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr h7)
  · rcases prime_of_fib_twelve hp (hrank 12 h12) with h2 | h3
    · exact Or.inl h2
    · exact Or.inr (Or.inl h3)

#print axioms rank_dvd_iff
#print axioms small_rank_shape
#print axioms rank_seed_transfer

end Erdos396SevenSeed
