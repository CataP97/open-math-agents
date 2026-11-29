import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

namespace Erdos1052Binary764

/-- Pocklington's criterion with potentially different witnesses for
the prime divisors of a known large part of `N-1`. -/
theorem prime_of_partial_order {N F : ℕ} (hN : 1 < N) (hF : F ∣ N - 1)
    (hsize : N < F ^ 2)
    (witness : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ F → ∃ a : ZMod N,
      a ^ (N - 1) = 1 ∧ IsUnit (a ^ ((N - 1) / ℓ) - 1)) :
    N.Prime := by
  by_contra hcomp
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : N ≠ 1)
  have hpFact : Fact p.Prime := ⟨hp⟩
  have hp_dvd : p ∣ N := Nat.minFac_dvd N
  let f : ZMod N →+* ZMod p := ZMod.castHom hp_dvd _
  let g := (N - 1).gcd (p - 1)
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_left (N - 1) (p - 1)
  change N - 1 = g * k at hk
  have hc : F.Coprime k := by
    by_contra hcf
    obtain ⟨ℓ, hℓ, hℓF, hℓk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcf
    obtain ⟨a, ha, hu⟩ := witness ℓ hℓ hℓF
    let b := f a
    have hb : b ^ (N - 1) = 1 := by
      simpa only [map_pow, map_one] using congrArg f ha
    have hb0 : b ≠ 0 := by
      intro hz
      rw [hz, zero_pow (Nat.sub_pos_of_lt hN).ne'] at hb
      exact zero_ne_one hb
    have horder : orderOf b ∣ g := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hb)
      (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hb0))
    obtain ⟨c, hc⟩ := hℓk
    have he : N - 1 = ℓ * (g * c) := by
      rw [hk, hc]
      ring
    have hdiv : g ∣ (N - 1) / ℓ := by
      rw [he, Nat.mul_div_cancel_left _ hℓ.pos]
      exact dvd_mul_right _ _
    have hpow : b ^ ((N - 1) / ℓ) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (horder.trans hdiv)
    have hu' : IsUnit (b ^ ((N - 1) / ℓ) - 1) := by
      simpa only [map_sub, map_pow, map_one] using hu.map f
    exact hu'.ne_zero (sub_eq_zero.mpr hpow)
  have hg : F ∣ g := hc.dvd_of_dvd_mul_right (hk ▸ hF)
  have hFle : F ≤ p - 1 :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (hg.trans (Nat.gcd_dvd_right _ _))
  have hpsq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hcomp
  exact (Nat.lt_irrefl N)
    (hsize.trans_le ((Nat.pow_le_pow_left (by omega : F ≤ p) 2).trans hpsq))

/-- Prime divisors of a product of explicitly certified primes occur in the list. -/
theorem prime_mem_of_dvd_prod {p : ℕ} (hp : p.Prime) (xs : List ℕ)
    (hprime : ∀ q ∈ xs, q.Prime) (h : p ∣ xs.prod) : p ∈ xs := by
  induction xs with
  | nil => exact (hp.not_dvd_one (by simpa using h)).elim
  | cons a tail ih =>
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with hhead | htail
    · have ha := hprime a (List.mem_cons_self ..)
      exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp ha).mp hhead))
    · exact List.mem_cons.mpr (Or.inr (ih
        (fun q hq ↦ hprime q (List.mem_cons_of_mem _ hq)) htail))

#print axioms prime_of_partial_order
#print axioms prime_mem_of_dvd_prod

end Erdos1052Binary764
