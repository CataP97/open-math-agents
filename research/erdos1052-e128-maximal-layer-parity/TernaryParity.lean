import Mathlib

/-! Exact parity of prime multiplicities in the residue-two binary components. -/

namespace Erdos1052LayerParity

open Finset

def residueTwoPrimes (m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun q => q % 3 = 2)

theorem odd_residue_two_total {m : ℕ} (hm : m % 3 = 2) :
    Odd (∑ q ∈ residueTwoPrimes m, m.factorization q) := by
  have hm0 : m ≠ 0 := by omega
  have hq3 : ¬3 ∣ m := by omega
  have hmcast : (m : ZMod 3) = -1 := by
    rw [← ZMod.natCast_mod m 3, hm]
    decide +kernel
  have each (q : ℕ) (hq : q ∈ m.primeFactors) : (q : ZMod 3) =
      if q % 3 = 2 then -1 else 1 := by
    have hq0 : q%3 ≠ 0 := fun h =>
      hq3 ((Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mem_primeFactors hq))
    have hqbound := Nat.mod_lt q (by decide : 0 < 3)
    rw [← ZMod.natCast_mod q 3]
    by_cases h : q%3 = 2
    · rw [if_pos h, h]
      decide +kernel
    · have h' : q%3=1 := by omega
      rw [if_neg h, h', Nat.cast_one]
  have hprod : (∏ q ∈ m.primeFactors,
      if q % 3 = 2 then (-1 : ZMod 3)^(m.factorization q) else 1) = -1 := by
    calc
      _ = ∏ q ∈ m.primeFactors, (q : ZMod 3) ^ (m.factorization q) := by
        apply prod_congr rfl
        intro q hq
        rw [each q hq]
        split <;> simp
      _ = (m : ZMod 3) := by
        simp only [← Nat.cast_pow, ← Nat.cast_prod, ← Nat.prod_primeFactors_pow_factorization hm0]
      _ = -1 := hmcast
  have h : (-1 : ZMod 3) ^ (∑ q ∈ residueTwoPrimes m, m.factorization q) = -1 := by
    simpa only [residueTwoPrimes, prod_ite, prod_const_one, mul_one, prod_pow_eq_pow_sum] using hprod
  rcases Nat.even_or_odd (∑ q ∈ residueTwoPrimes m, m.factorization q) with he | ho
  · rw [he.neg_one_pow] at h
    exact ((by decide : (1 : ZMod 3) ≠ -1) h).elim
  · exact ho

/-- If the only new residue-two prime is `q`, and the only old increase
is one copy of `F`, the valuation at `q` is odd. -/
theorem only_fresh_prime_odd {B C F q : ℕ}
    (hB : B % 3 = 2) (hC : C % 3 = 2)
    (hin : F ∈ residueTwoPrimes B) (hfresh : q ∉ residueTwoPrimes B)
    (hset : residueTwoPrimes C = insert q (residueTwoPrimes B))
    (hval : ∀ p ∈ residueTwoPrimes B,
      C.factorization p = B.factorization p + (if p=F then 1 else 0)) :
    Odd (C.factorization q) := by
  have hsum : (∑ p ∈ residueTwoPrimes B, C.factorization p) =
      (∑ p ∈ residueTwoPrimes B, B.factorization p) + 1 := by
    calc
      _ = ∑ p ∈ residueTwoPrimes B, (B.factorization p + (if p=F then 1 else 0)) :=
        sum_congr rfl hval
      _ = _ := by rw [sum_add_distrib, sum_ite_eq']; simp [hin]
  have ho := odd_residue_two_total hB
  have hn := odd_residue_two_total hC
  rw [hset, sum_insert hfresh, hsum] at hn
  rw [Nat.odd_iff] at ho hn ⊢
  omega

theorem lift_unit_successor {r x k : ℕ} (hr : r.Prime) (hro : Odd r)
    (hrx : r ∣ x+1) (hko : Odd k) :
    (x^k+1).factorization r = (x+1).factorization r + k.factorization r := by
  let : Fact r.Prime := ⟨hr⟩
  have hnx : ¬ r ∣ x := by
    intro h
    exact hr.not_dvd_one ((Nat.dvd_add_right h).mp hrx)
  simpa only [Nat.factorization_def _ hr, one_pow] using
    (padicValNat.pow_add_pow (p := r) (x := x) (y := 1) hro hrx hnx hko)

theorem odd_outside_supply {E B O : ℕ} (he : Even E) (hb : Odd B) (h : E = B + O) :
    Odd O := by
  rw [Nat.even_iff] at he
  rw [Nat.odd_iff] at hb ⊢
  omega

#print axioms odd_residue_two_total
#print axioms only_fresh_prime_odd
#print axioms lift_unit_successor
#print axioms odd_outside_supply

end Erdos1052LayerParity
