import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparison of two unitary-divisor balances with an identical odd core. -/

namespace Erdos1052ExponentAntichain

open Finset

def Balance (c C a : ℕ) (S : Finset ℕ) : Prop :=
  (2 ^ a + 1) * C * (∏ p ∈ S, (p + 1)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p

def OddSupport (c : ℕ) (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c

def abundance (S : Finset ℕ) : ℚ := ∏ p ∈ S, (1 + 1 / (p : ℚ))

theorem shift_dvd {q p : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hp : p.Prime) (hp2 : p ≠ 2) (h : q ∣ p + 1) : 2 * q ∣ p + 1 := by
  have he : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with rfl | ho
    · exact (hp2 rfl).elim
    · omega
  exact ((Nat.coprime_primes Nat.prime_two hq).mpr hq2.symm).mul_dvd_of_dvd_of_dvd he h

private theorem mem_of_supply {c C a : ℕ} {S : Finset ℕ} (hS : OddSupport c S)
    (he : Balance c C a S) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpc : ¬ p ∣ c)
    (hd : p ∣ (2 ^ a + 1) * C * (∏ q ∈ S, (q + 1))) : p ∈ S := by
  rw [he] at hd
  rcases hp.dvd_mul.mp hd with hd | hd
  · rcases hp.dvd_mul.mp hd with h | h
    · exact (hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)).elim
    · rcases hp.dvd_mul.mp h with h | h
      · exact (hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          (hp.dvd_of_dvd_pow h))).elim
      · exact (hpc h).elim
  · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
    rwa [((Nat.prime_dvd_prime_iff_eq hp (hS q hq).1).mp hpq)]

theorem support_mono {c C a b : ℕ} {S T : Finset ℕ}
    (hS : OddSupport c S) (hT : OddSupport c T) (ha : Balance c C a S)
    (hb : Balance c C b T) (hdiv : (2 ^ a + 1 : ℕ) ∣ 2 ^ b + 1) : S ⊆ T := by
  classical
  by_contra hn
  have hne : (S \ T).Nonempty := nonempty_iff_ne_empty.mpr
    (fun h => hn (sdiff_eq_empty_iff_subset.mp h))
  let p := (S \ T).max' hne
  have hp : p ∈ S \ T := max'_mem _ hne
  obtain ⟨hpS, hpT⟩ := mem_sdiff.mp hp
  obtain ⟨pp, p2, pc⟩ := hS p hpS
  apply hpT
  have hm := mem_of_supply hT hb pp p2 pc
  have hd : p ∣ (2 ^ a + 1) * C * (∏ q ∈ S, (q + 1)) := by
    rw [ha]
    exact (dvd_prod_of_mem (fun q => q) hpS).mul_left _
  rcases pp.dvd_mul.mp hd with hfixed | hshifts
  · exact hm ((hfixed.trans (mul_dvd_mul hdiv (dvd_refl C))).mul_right _)
  · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp hshifts
    have hmul := Nat.le_of_dvd (Nat.succ_pos q) (shift_dvd pp p2 (hS q hq).1 (hS q hq).2.1 hpq)
    have hlt : p < q := by have := pp.two_le; omega
    have hqT : q ∈ T := by
      by_contra h
      exact (not_lt_of_ge (le_max' (S \ T) q (mem_sdiff.mpr ⟨hq, h⟩))) hlt
    exact hm ((hpq.trans (dvd_prod_of_mem (fun q => q + 1) hqT)).mul_left _)

theorem quotient_balance {c C a b d s : ℕ} {S T : Finset ℕ} (hc : 0 < c)
    (hS : OddSupport c S) (ha : Balance c C a S) (hb : Balance c C b T)
    (hST : S ⊆ T) (hexp : b = a + d) (hs : 2 ^ b + 1 = (2 ^ a + 1) * s) :
    s * (∏ p ∈ T \ S, (p + 1)) = 2 ^ d * ∏ p ∈ T \ S, p := by
  have hK : 0 < (2 * (2 ^ a * c)) * ∏ p ∈ S, p :=
    Nat.mul_pos (by positivity) (prod_pos fun p hp => (hS p hp).1.pos)
  apply Nat.eq_of_mul_eq_mul_right hK
  have hpow : (2 : ℕ) ^ b = 2 ^ a * 2 ^ d := by rw [hexp, pow_add]
  unfold Balance at ha hb
  rw [← prod_sdiff hST, ← prod_sdiff hST (f := fun p => p), hs, hpow] at hb
  calc
    _ = ((2 ^ a + 1) * s) * C * ((∏ p ∈ T \ S, (p + 1)) * ∏ p ∈ S, (p + 1)) := by
      rw [← ha]; ring
    _ = _ := by rw [hb]; ring

theorem quotient_abundance {a b d s : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, 0 < p)
    (hexp : b = a + d) (hs : 2 ^ b + 1 = (2 ^ a + 1) * s)
    (he : s * (∏ p ∈ P, (p + 1)) = 2 ^ d * ∏ p ∈ P, p) :
    abundance P = (1 + 1 / (2 : ℚ) ^ a) / (1 + 1 / (2 : ℚ) ^ b) := by
  have hspos : 0 < (s : ℚ) := by
    apply Nat.cast_pos.mpr
    by_contra! hn
    have : s = 0 := by omega
    simp [this] at hs
  have hprod : 0 < ∏ p ∈ P, (p : ℚ) :=
    prod_pos fun p hp => by exact_mod_cast hP p hp
  have hQ : (s : ℚ) * (∏ p ∈ P, ((p : ℚ) + 1)) = 2 ^ d * ∏ p ∈ P, (p : ℚ) := by
    have cast := congrArg (fun n : ℕ => (n : ℚ)) he
    push_cast at cast
    exact cast
  have hweight : abundance P = (2 : ℚ) ^ d / s := by
    rw [abundance, prod_congr rfl (g := fun p : ℕ => ((p : ℚ) + 1) / p) (fun p hp => by
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hP p hp).ne'
      field_simp), prod_div_distrib]
    apply (div_eq_div_iff hprod.ne' hspos.ne').mpr
    rwa [mul_comm _ (s : ℚ)]
  let x : ℚ := 2 ^ a
  let y : ℚ := 2 ^ b
  have hx : 0 < x := by positivity
  have hy : 0 < y := by positivity
  have hd : y = x * 2 ^ d := by dsimp [x, y]; rw [hexp, pow_add]
  have hseed : y + 1 = (x + 1) * (s : ℚ) := by
    dsimp [x, y]
    exact_mod_cast hs
  rw [hweight]
  change (2 : ℚ) ^ d / s = (1 + 1 / x) / (1 + 1 / y)
  have hy' : 0 < 1 + 1 / y := by positivity
  apply (div_eq_div_iff hspos.ne' hy'.ne').mpr
  calc
    _ = (2 : ℚ) ^ d * ((y + 1) / y) := by field_simp
    _ = (2 : ℚ) ^ d * (((x + 1) * s) / y) := by rw [hseed]
    _ = (1 + 1 / x) * s := by rw [hd]; have hd0 : (2 : ℚ) ^ d ≠ 0 := by positivity
                              field_simp

theorem new_prime_lower {a b : ℕ} {P : Finset ℕ}
    (hEq : abundance P = (1 + 1 / (2 : ℚ) ^ a) / (1 + 1 / (2 : ℚ) ^ b))
    {p : ℕ} (hp : p ∈ P) (hp0 : 0 < p) : 2 ^ a < p := by
  let x : ℚ := 2 ^ a
  let y : ℚ := 2 ^ b
  have hx : 0 < x := by positivity
  have hy : 0 < y := by positivity
  have hProd : 1 + 1 / (p : ℚ) ≤ abundance P := by
    have hsubset : ({p} : Finset ℕ) ⊆ P := singleton_subset_iff.mpr hp
    have h := prod_le_prod_of_subset_of_one_le
      (f := fun n : ℕ => (1 + 1 / (n : ℚ))) hsubset
      (fun n _ => by positivity) (fun n _ _ => by
        have hi : (0 : ℚ) ≤ 1 / (n : ℚ) := by positivity
        linarith)
    simpa [abundance] using h
  rw [hEq] at hProd
  change 1 + 1 / (p : ℚ) ≤ (1 + 1 / x) / (1 + 1 / y) at hProd
  by_contra! hge
  have hp' : (p : ℚ) ≤ x := by dsimp [x]; exact_mod_cast hge
  have hp0' : 0 < (p : ℚ) := by exact_mod_cast hp0
  have hi := one_div_le_one_div_of_le hp0' hp'
  have hl : (1 + 1 / x) / (1 + 1 / y) < 1 + 1 / x :=
    div_lt_self (by positivity) (lt_add_of_pos_right 1 (by positivity))
  linarith

set_option maxHeartbeats 500000 in
theorem quotient_abundance_lower {a b : ℕ} {P : Finset ℕ}
    (hbig : 3 * a ≤ b)
    (hEq : abundance P = (1 + 1 / (2 : ℚ) ^ a) / (1 + 1 / (2 : ℚ) ^ b)) :
    ((2 : ℚ) ^ a) ^ 2 / (((2 : ℚ) ^ a) ^ 2 - (2 : ℚ) ^ a + 1) ≤ abundance P := by
  let x : ℚ := 2 ^ a
  let y : ℚ := 2 ^ b
  have hx : 0 < x := by positivity
  have hy : 0 < y := by positivity
  have hxy : x ^ 3 ≤ y := by
    dsimp [x, y]
    rw [← pow_mul, Nat.mul_comm a]
    exact pow_le_pow_right₀ (by decide : (1 : ℚ) ≤ 2) hbig
  have hx3 : 0 < x ^ 3 := by positivity
  have hden : 0 < x ^ 2 - x + 1 := by nlinarith [sq_nonneg (x - 1 / 2)]
  rw [hEq]
  change x ^ 2 / (x ^ 2 - x + 1) ≤ (1 + 1 / x) / (1 + 1 / y)
  calc
    _ = (1 + 1 / x) / (1 + 1 / x ^ 3) := by
      have h1 : 1 + 1 / x = (x + 1) / x := by rw [add_div, div_self hx.ne']
      have h2 : 1 + 1 / x ^ 3 = (x ^ 3 + 1) / x ^ 3 := by
        rw [add_div, div_self hx3.ne']
      rw [h1, h2, div_div_eq_mul_div, div_mul_eq_mul_div, div_div,
        div_eq_div_iff hden.ne' (by positivity)]
      ring
    _ ≤ _ := div_le_div_of_nonneg_left
      (show 0 ≤ 1 + 1 / x by positivity) (show 0 < 1 + 1 / y by positivity)
      (add_le_add (le_refl (1 : ℚ)) (one_div_le_one_div_of_le hx3 hxy))

#print axioms Erdos1052ExponentAntichain.support_mono
#print axioms Erdos1052ExponentAntichain.quotient_balance
#print axioms Erdos1052ExponentAntichain.quotient_abundance
#print axioms Erdos1052ExponentAntichain.new_prime_lower
#print axioms Erdos1052ExponentAntichain.quotient_abundance_lower

end Erdos1052ExponentAntichain
