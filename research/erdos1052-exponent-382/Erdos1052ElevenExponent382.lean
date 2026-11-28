import Erdos1052LargePrimes
import Erdos1052ElevenNumbers
import Erdos1052ElevenResidueData
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum.Prime

/-! The repeated-11 exponent bound expressed using the unitary product identity. -/

set_option exponentiation.threshold 2500

namespace Erdos1052ElevenExponentExclusions

open Erdos1052ElevenResidueData

open Erdos1052ElevenNumbers
open Finset

/-- The established product identity for unitary perfect numbers. -/
def ProductPerfect (n : ℕ) : Prop :=
  (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n ∧ 0 < n

private theorem fact2_eq (n : ℕ) : n.factorization 2 = padicValNat 2 n :=
  Nat.factorization_def n Nat.prime_two

private theorem two_dvd_from_class {n : ℕ} (ha : padicValNat 2 n % 4 = 2) : 2 ∣ n :=
  Nat.dvd_of_factorization_pos (by rw [fact2_eq]; omega : n.factorization 2 ≠ 0)

-- The following elementary component lemmas are shared with the merged
-- reductions of Erdős 1052. Here their input is the product identity.

theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

theorem simple_of_unique_repeated {n z : ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) :
    z ∣ n ∧ ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
  refine ⟨(dvd_pow_self z two_ne_zero).trans ((hS z).mpr rfl).2.2, fun r hr hr2 hrz => ?_⟩
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hpos : 0 < n.factorization r := hrp.factorization_pos_of_dvd hn hrd
  by_contra hne
  have h2 : 2 ≤ n.factorization r := by omega
  have : r ^ 2 ∣ n := (hrp.pow_dvd_iff_le_factorization hn).mpr h2
  exact hrz ((hS r).mp ⟨hrp, hr2, this⟩)

theorem cop2 {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) : Nat.Coprime c 2 :=
  (Nat.coprime_primes hc Nat.prime_two).mpr hc2

theorem dvd_of_dvd_two_mul {n c : ℕ} (hc : Nat.Coprime c 2) (h : c ∣ 2 * n) : c ∣ n :=
  hc.dvd_of_dvd_mul_left h

-- A divisor of one factor 1 + q^e(q) divides 2n.
theorem dvd_two_mul_of_src {n q c : ℕ} (h : ProductPerfect n) (hq : q ∈ n.primeFactors)
    (hc : c ∣ 1 + q ^ n.factorization q) : c ∣ 2 * n := by
  rw [← h.1]
  exact hc.trans (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq)

-- Two different sources of c give c * c dividing 2n.
theorem two_src {n q1 q2 c : ℕ} (h : ProductPerfect n) (hq1 : q1 ∈ n.primeFactors)
    (hq2 : q2 ∈ n.primeFactors) (hne : q1 ≠ q2)
    (h1 : c ∣ 1 + q1 ^ n.factorization q1) (h2 : c ∣ 1 + q2 ^ n.factorization q2) :
    c * c ∣ 2 * n := by
  rw [← h.1, ← Finset.mul_prod_erase _ _ hq1,
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, hq2⟩), ← mul_assoc]
  exact Dvd.dvd.mul_right (mul_dvd_mul h1 h2) _

private theorem factor_of_component {n q p : ℕ} (h : ProductPerfect n)
    (hq : q ∈ n.primeFactors) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 1 + q ^ n.factorization q) : p ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hp, dvd_of_dvd_two_mul (cop2 hp hp2) (dvd_two_mul_of_src h hq hd), h.2.ne'⟩

private theorem factor_of_eleven_power {n r p : ℕ} (h : ProductPerfect n)
    (h11 : 11 ∈ n.primeFactors) (he : n.factorization 11 % 4 = 2)
    (hr : r ∣ n.factorization 11 / 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 1 + 11 ^ (2 * r)) : p ∈ n.primeFactors := by
  let m := n.factorization 11 / 2
  have he' : n.factorization 11 = 2 * m := by dsimp [m]; omega
  have hm : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  obtain ⟨u, hu⟩ := hr
  change m = r * u at hu
  have huOdd : Odd u := (Nat.odd_mul.mp (hu ▸ hm)).2
  have hExp : n.factorization 11 = (2 * r) * u := by rw [he', hu, Nat.mul_assoc]
  apply factor_of_component h h11 hp hp2
  apply hd.trans
  calc
    1 + 11 ^ (2*r) ∣ 1 + (11 ^ (2*r)) ^ u := by
      simpa only [one_pow, add_comm] using Odd.nat_add_dvd_pow_add_pow (11 ^ (2*r) : ℕ) 1 huOdd
    _ = 1 + 11 ^ n.factorization 11 := by rw [← pow_mul, ← hExp]

private theorem duplicate_simple_source {n q r p : ℕ} (h : ProductPerfect n)
    (hUnique : ∀ z, z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n ↔ z = 11)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hq : q ∈ n.primeFactors)
    (hr : r ∈ n.primeFactors) (hqr : q ≠ r)
    (hDq : p ∣ 1 + q ^ n.factorization q) (hDr : p ∣ 1 + r ^ n.factorization r) : False := by
  have hTwo : p ^ 2 ∣ 2 * n := by
    simpa only [pow_two] using two_src h hq hr hqr hDq hDr
  exact hp11 ((hUnique p).mp
    ⟨hp, hp2, dvd_of_dvd_two_mul ((cop2 hp hp2).pow_left 2) hTwo⟩)

private theorem five_from_two {n : ℕ} (ha : padicValNat 2 n % 4 = 2) :
    5 ∣ 1 + 2 ^ n.factorization 2 := by
  let b := padicValNat 2 n / 2
  have hExp : padicValNat 2 n = 2 * b := by dsimp [b]; omega
  have hOdd : Odd b := Nat.odd_iff.mpr (by dsimp [b]; omega)
  rw [fact2_eq n, hExp, pow_mul, show (2 : ℕ)^2 = 4 by decide, add_comm 1]
  simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow 4 1 hOdd

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
/-- These primes cannot divide half the exponent of the sole repeated odd
prime 11 in the branch a=2 mod 4 and e=2 mod 4. -/
theorem excluded_half_exponent_divisors
    {n : ℕ} (h : ProductPerfect n)
    (hUnique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : n.factorization 11 % 4 = 2) (ha : padicValNat 2 n % 4 = 2) (h13 : ¬ 13 ∣ n) :
    ∀ r ∈ ({3, 5, 11, 13, 19, 23, 61, 89, 113, 127, 131, 137, 139, 149, 163, 97, 101} : Finset ℕ),
      ¬ r ∣ n.factorization 11 / 2 := by
  have h11 : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by norm_num, (dvd_pow_self 11 (by decide : (2 : ℕ) ≠ 0)).trans ((hUnique 11).mpr rfl).2.2, h.2.ne'⟩
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_from_class ha, h.2.ne'⟩
  have h5 := factor_of_component h h2 Nat.prime_five (by decide) (five_from_two ha)
  obtain ⟨_, hsimple⟩ := simple_of_unique_repeated h.2.ne' hUnique
  have shift (q p : ℕ) (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (hq11 : q ≠ 11)
      (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 1 + q) : p ∈ n.primeFactors := by
    apply factor_of_component h hq hp hp2
    rwa [hsimple q hq hq2 hq11, pow_one]
  have bad3 (q : ℕ) (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (hq11 : q ≠ 11)
      (hq5 : q ≠ 5) (hd : 3 ∣ 1 + q) : False := by
    apply duplicate_simple_source h hUnique Nat.prime_three (by decide) (by decide) hq h5 hq5
    · rwa [hsimple q hq hq2 hq11, pow_one]
    · rw [hsimple 5 h5 (by decide) (by decide), pow_one]
      decide
  have bad5 (q : ℕ) (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2)
      (hq11 : q ≠ 11) (hd : 5 ∣ 1 + q) : False := by
    apply duplicate_simple_source h hUnique Nat.prime_five (by decide) (by decide) hq h2 hq2
    · rwa [hsimple q hq hq2 hq11, pow_one]
    · exact five_from_two ha
  have badSquare (q p : ℕ) (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (hq11 : q ≠ 11)
      (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p^2 ∣ 1+q) : False := by
    have hComp : p^2 ∣ 1+q^n.factorization q := by
      rwa [hsimple q hq hq2 hq11, pow_one]
    have hSquare : p^2 ∣ n :=
      dvd_of_dvd_two_mul ((cop2 hp hp2).pow_left 2) (dvd_two_mul_of_src h hq hComp)
    exact hp11 ((hUnique p).mp ⟨hp,hp2,hSquare⟩)
  intro r hr hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h13In := factor_of_eleven_power h h11 he hd (p := 13) (by norm_num) (by decide) (by decide)
    exact h13 (Nat.dvd_of_mem_primeFactors h13In)
  · have hq := factor_of_eleven_power h h11 he hd prime_212601841 (by decide) (by decide)
    have h29 := shift 212601841 29 hq (by decide) (by decide) (by norm_num) (by decide) (by decide)
    exact bad3 29 h29 (by decide) (by decide) (by decide) (by decide)
  · have hq := factor_of_eleven_power h h11 he hd (p := 251857) (by norm_num) (by decide) (by decide)
    have h125929 := shift 251857 125929 hq (by decide) (by decide) (by norm_num) (by decide) (by decide)
    exact bad5 125929 h125929 (by decide) (by decide) (by decide)
  · have hq := factor_of_eleven_power h h11 he hd prime_9768997162071483134919121
      (by decide) (by decide)
    have h929 := shift 9768997162071483134919121 929 hq (by decide) (by decide) (by norm_num)
      (by decide) (by decide)
    exact bad3 929 h929 (by decide) (by decide) (by decide) (by decide)
  · exact bad5 1990415149 (factor_of_eleven_power h h11 he hd prime_1990415149 (by decide) (by decide))
      (by decide) (by decide) (by decide)
  · have hq := factor_of_eleven_power h h11 he hd (p := 201757) (by norm_num) (by decide) (by decide)
    have h281 := shift 201757 281 hq (by decide) (by decide) (by norm_num) (by decide) (by decide)
    exact bad3 281 h281 (by decide) (by decide) (by decide) (by decide)
  · have h733 := factor_of_eleven_power h h11 he hd (p := 733) (by norm_num) (by decide) (by decide)
    have h367 := shift 733 367 h733 (by decide) (by decide) (by norm_num) (by decide) (by decide)
    have h23 := shift 367 23 h367 (by decide) (by decide) (by norm_num) (by decide) (by decide)
    exact bad3 23 h23 (by decide) (by decide) (by decide) (by decide)
  · have h46993 := factor_of_eleven_power h h11 he hd (p := 46993) (by norm_num) (by decide) (by decide)
    have h23497 := shift 46993 23497 h46993 (by decide) (by decide) (by norm_num) (by decide) (by decide)
    have h61 := factor_of_eleven_power h h11 he (r := 1) (one_dvd _) (p := 61)
      (by norm_num) (by decide) (by decide)
    apply duplicate_simple_source h hUnique (p := 31) (by norm_num) (by decide) (by decide)
      h23497 h61 (by decide)
    · rw [hsimple 23497 h23497 (by decide) (by decide), pow_one]
      decide
    · rw [hsimple 61 h61 (by decide) (by decide), pow_one]
      decide
  · exact bad3 3617 (factor_of_eleven_power h h11 he hd (by norm_num) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact bad5 33529 (factor_of_eleven_power h h11 he hd (by norm_num) (by decide) (by decide))
      (by decide) (by decide) (by decide)
  · exact bad3 1049 (factor_of_eleven_power h h11 he hd (by norm_num) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact bad3 2741 (factor_of_eleven_power h h11 he hd (by norm_num) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact bad3 557 (factor_of_eleven_power h h11 he hd (by norm_num) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact bad5 1789 (factor_of_eleven_power h h11 he hd (by norm_num) (by decide) (by decide))
      (by decide) (by decide) (by decide)
  · exact bad3 16301 (factor_of_eleven_power h h11 he hd (by norm_num) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)

  · have hPrime : factorAt97.Prime := Erdos1052Pocklington.prime_eleven_r97_factor
    have hq := factor_of_eleven_power h h11 he hd hPrime (by decide) (by decide)
    have h1993 := shift factorAt97 1993 hq (by decide) (by decide) (by norm_num) (by decide) (by decide)
    have h997 := shift 1993 997 h1993 (by decide) (by decide) (by norm_num) (by decide) (by decide)
    have h499 := shift 997 499 h997 (by decide) (by decide) (by norm_num) (by decide) (by decide)
    exact badSquare 499 5 h499 (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · have h3637 := factor_of_eleven_power h h11 he hd
      (p := 3637) (by norm_num) (by decide) (by decide)
    have h17 := shift 3637 17 h3637 (by decide) (by decide) (by norm_num) (by decide) (by decide)
    exact badSquare 17 3 h17 (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)

/-- A factor of residue two modulo three can certify another donor of 3
without a primality certificate for the whole factor. -/
private theorem excluded_by_residue_value {n r d : ℕ} (h : ProductPerfect n)
    (hUnique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : n.factorization 11 % 4 = 2) (ha : padicValNat 2 n % 4 = 2)
    (heDiv : r ∣ n.factorization 11/2)
    (hMod : d % 3 = 2) (hOdd : ¬ 2 ∣ d) (hNo5 : ¬ 5 ∣ d) (hNo11 : ¬ 11 ∣ d)
    (hDiv : d ∣ 1 + 11^(2*r)) : False := by
  obtain ⟨q, hq, hqD, hqMod⟩ := exists_prime_mod3 _ hMod
  have hq2 : q ≠ 2 := fun h => hOdd (h ▸ hqD)
  have hq5 : q ≠ 5 := fun h => hNo5 (h ▸ hqD)
  have hq11 : q ≠ 11 := fun h => hNo11 (h ▸ hqD)
  have h11 : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by norm_num, (dvd_pow_self 11 (by decide : (2 : ℕ) ≠ 0)).trans ((hUnique 11).mpr rfl).2.2, h.2.ne'⟩
  have hqIn := factor_of_eleven_power h h11 he heDiv hq hq2 (hqD.trans hDiv)
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_from_class ha, h.2.ne'⟩
  have h5 := factor_of_component h h2 Nat.prime_five (by decide) (five_from_two ha)
  obtain ⟨_, hSimple⟩ := simple_of_unique_repeated h.2.ne' hUnique
  apply duplicate_simple_source h hUnique Nat.prime_three (by decide) (by decide) hqIn h5 hq5
  · rw [hSimple q hqIn hq2 hq11, pow_one]
    apply Nat.dvd_iff_mod_eq_zero.mpr
    rw [Nat.add_mod, hqMod]
  · rw [hSimple 5 h5 (by decide) (by decide), pow_one]
    decide

/-- A divisor equal to two modulo three forces a new simple supplier of
three. The divisor itself may be composite. -/
theorem excluded_by_residue_witness
    {n : ℕ} (h : ProductPerfect n)
    (hUnique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : n.factorization 11 % 4 = 2) (ha : padicValNat 2 n % 4 = 2) :
    ∀ row ∈ residueWitnesses, ¬ row.1 ∣ n.factorization 11 / 2 := by
  intro row hRow heDiv
  obtain ⟨hMod,hOdd,hNo5,hNo11,hDiv⟩ := residue_certificate row hRow
  exact excluded_by_residue_value h hUnique he ha heDiv hMod hOdd hNo5 hNo11 hDiv

/-- Every prime divisor of the odd half-exponent is at least 191. -/
theorem eleven_half_prime_dvd_ge_191 {n q : ℕ} (h : ProductPerfect n)
    (hUnique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : n.factorization 11 % 4 = 2) (ha : padicValNat 2 n % 4 = 2)
    (h13 : ¬ 13 ∣ n) (hq : q.Prime) (hD : q ∣ n.factorization 11/2) : 191 ≤ q := by
  by_contra! hLt
  have hOdd : Odd (n.factorization 11/2) := Nat.odd_iff.mpr (by omega)
  have hq2 : q ≠ 2 := fun heq => (Nat.not_even_iff_odd.mpr hOdd)
    (even_iff_two_dvd.mpr (heq ▸ hD))
  rcases prime_below_191_cases ⟨q,hLt⟩ hq hq2 with hOld | ⟨row,hRow,hr⟩
  · exact excluded_half_exponent_divisors h hUnique he ha h13 _ hOld hD
  · exact excluded_by_residue_witness h hUnique he ha row hRow (hr ▸ hD)

/-- In the repeated-11 branch every prime divisor of the odd half-exponent
is at least 191, so the exponent is at least 382. -/
theorem eleven_exponent_ge_382
    {n : ℕ} (h : ProductPerfect n)
    (hUnique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : n.factorization 11 % 4 = 2) (ha : padicValNat 2 n % 4 = 2)
    (he6 : 6 ≤ n.factorization 11) (h13 : ¬ 13 ∣ n) :
    382 ≤ n.factorization 11 := by
  let m := n.factorization 11/2
  have hm : 1 < m := by dsimp [m]; omega
  obtain ⟨q,hq,hD⟩ := Nat.exists_prime_and_dvd hm.ne'
  have hLow := eleven_half_prime_dvd_ge_191 h hUnique he ha h13 hq hD
  have hSize := hLow.trans (Nat.le_of_dvd (by omega : 0 < m) hD)
  dsimp [m] at hSize
  omega

#print axioms excluded_half_exponent_divisors
#print axioms excluded_by_residue_witness
#print axioms eleven_exponent_ge_382


/-- Combining the new exponent cutoff with the weighted supplier bound. -/
theorem thresholds_from_exponent_382 {e a : ℕ} (he : 382 ≤ e) (ha : a % 4 = 2) :
    ((∃ t, e ≤ 1+2*t ∧ 83*t < 24*a) → 662 ≤ a) ∧
      ((∃ t, e ≤ 1+t ∧ 83*t < 24*a) → 1318 ≤ a) := by
  constructor
  · rintro ⟨t, ht, hA⟩
    omega
  · rintro ⟨t, ht, hA⟩
    omega

#print axioms thresholds_from_exponent_382


set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
private theorem extra_chain_excluded {n : ℕ} (h : ProductPerfect n)
    (hUnique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : n.factorization 11 % 4 = 2) (ha : padicValNat 2 n % 4 = 2) (h13 : ¬ 13 ∣ n) :
    ∀ r ∈ extraChainExclusions, ¬ r ∣ n.factorization 11/2 := by
  have h11 : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by norm_num, (dvd_pow_self 11 (by decide : (2 : ℕ) ≠ 0)).trans ((hUnique 11).mpr rfl).2.2,
      h.2.ne'⟩
  have hTwoIn : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_from_class ha,h.2.ne'⟩
  have h5 := factor_of_component h hTwoIn Nat.prime_five (by decide) (five_from_two ha)
  have h61 := factor_of_eleven_power h h11 he (r := 1) (one_dvd _)
    (p := 61) (by norm_num) (by decide) (by decide)
  obtain ⟨_,hSimple⟩ := simple_of_unique_repeated h.2.ne' hUnique
  have fromShift (q p : ℕ) (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (hq11 : q ≠ 11)
      (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 1+q) : p ∈ n.primeFactors := by
    apply factor_of_component h hq hp hp2
    rwa [hSimple q hq hq2 hq11,pow_one]
  have squareConflict (q p : ℕ) (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (hq11 : q ≠ 11)
      (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p^2 ∣ 1+q) : False := by
    have hComp : p^2 ∣ 1+q^n.factorization q := by rwa [hSimple q hq hq2 hq11,pow_one]
    have hSquare : p^2 ∣ n :=
      dvd_of_dvd_two_mul ((cop2 hp hp2).pow_left 2) (dvd_two_mul_of_src h hq hComp)
    exact hp11 ((hUnique p).mp ⟨hp,hp2,hSquare⟩)
  have sourceConflict (q p s : ℕ) (hq : q ∈ n.primeFactors) (hs : s ∈ n.primeFactors)
      (hq2 : q ≠ 2) (hq11 : q ≠ 11) (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11)
      (hNe : q ≠ s) (hd : p ∣ 1+q) (hSource : p ∣ 1+s^n.factorization s) : False := by
    apply duplicate_simple_source h hUnique hp hp2 hp11 hq hs hNe _ hSource
    rwa [hSimple q hq hq2 hq11,pow_one]
  have hSource3 : 3 ∣ 1+5^n.factorization 5 := by
    rw [hSimple 5 h5 (by decide) (by decide),pow_one]
    decide
  have hSource31 : 31 ∣ 1+61^n.factorization 61 := by
    rw [hSimple 61 h61 (by decide) (by decide),pow_one]
    decide
  intro r hr hD
  simp only [extraChainExclusions,Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl
  · have h0 := factor_of_eleven_power h h11 he hD (p := 678577)
      (by norm_num) (by decide) (by decide)
    have h1 := fromShift 678577 339289 h0 (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact sourceConflict 339289 5 2 h1 hTwoIn (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (five_from_two ha)
  · have h0 := factor_of_eleven_power h h11 he hD (p := 2749)
      (by norm_num) (by decide) (by decide)
    exact squareConflict 2749 5 h0 (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide)
  · have h0 := factor_of_eleven_power h h11 he hD (p := 162649)
      (by norm_num) (by decide) (by decide)
    exact squareConflict 162649 5 h0 (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide)
  · have h0 := factor_of_eleven_power h h11 he hD (p := 61681)
      (by norm_num) (by decide) (by decide)
    have h1 := fromShift 61681 30841 h0 (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    have h2 := fromShift 30841 2203 h1 (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    have h3 := fromShift 2203 19 h2 (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact sourceConflict 19 5 2 h3 hTwoIn (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (five_from_two ha)
  · have h0 := factor_of_eleven_power h h11 he hD (p := 21903109)
      prime_21903109 (by decide) (by decide)
    exact sourceConflict 21903109 5 2 h0 hTwoIn (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (five_from_two ha)
  · have h0 := factor_of_eleven_power h h11 he hD (p := 6044564215380877)
      prime_6044564215380877 (by decide) (by decide)
    have h1 := fromShift 6044564215380877 107 h0 (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact squareConflict 107 3 h1 (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide)
  · have h0 := factor_of_eleven_power h h11 he hD (p := 13789)
      (by norm_num) (by decide) (by decide)
    exact sourceConflict 13789 5 2 h0 hTwoIn (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (five_from_two ha)
  · have h0 := factor_of_eleven_power h h11 he hD (p := 9337)
      (by norm_num) (by decide) (by decide)
    have h1 := fromShift 9337 23 h0 (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact sourceConflict 23 3 5 h1 h5 (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) hSource3
  · have h0 := factor_of_eleven_power h h11 he hD (p := 9553874627449)
      prime_9553874627449 (by decide) (by decide)
    exact squareConflict 9553874627449 5 h0 (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide)
  · have h0 := factor_of_eleven_power h h11 he hD (p := 539881)
      (by norm_num) (by decide) (by decide)
    exact squareConflict 539881 7 h0 (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide)
  · have h0 := factor_of_eleven_power h h11 he hD (p := 146033358781)
      prime_146033358781 (by decide) (by decide)
    have h1 := fromShift 146033358781 73016679391 h0 (by decide) (by decide)
      prime_73016679391 (by decide) (by decide)
    have h2 := fromShift 73016679391 89 h1 (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact squareConflict 89 3 h2 (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide)
  · have h0 := factor_of_eleven_power h h11 he hD (p := 486817)
      (by norm_num) (by decide) (by decide)
    have h1 := fromShift 486817 19 h0 (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact sourceConflict 19 5 2 h1 hTwoIn (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (five_from_two ha)
  · have h0 := factor_of_eleven_power h h11 he hD (p := 5749)
      (by norm_num) (by decide) (by decide)
    exact squareConflict 5749 5 h0 (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide)
  · have h0 := factor_of_eleven_power h h11 he hD (p := 25969)
      (by norm_num) (by decide) (by decide)
    exact sourceConflict 25969 5 2 h0 hTwoIn (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (five_from_two ha)
  · have h0 := factor_of_eleven_power h h11 he hD (p := 144409)
      (by norm_num) (by decide) (by decide)
    exact sourceConflict 144409 5 2 h0 hTwoIn (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (five_from_two ha)
  · have h0 := factor_of_eleven_power h h11 he hD (p := 13513)
      (by norm_num) (by decide) (by decide)
    have h1 := fromShift 13513 29 h0 (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact sourceConflict 29 3 5 h1 h5 (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) hSource3
  · have h0 := factor_of_eleven_power h h11 he hD (p := 7213)
      (by norm_num) (by decide) (by decide)
    have h1 := fromShift 7213 3607 h0 (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    have h2 := fromShift 3607 41 h1 (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact sourceConflict 41 3 5 h2 h5 (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) hSource3
  · have h0 := factor_of_eleven_power h h11 he hD (p := 2317453)
      prime_2317453 (by decide) (by decide)
    have h1 := fromShift 2317453 773 h0 (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact squareConflict 773 3 h1 (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide)
  · have h0 := factor_of_eleven_power h h11 he hD (p := 12352297)
      prime_12352297 (by decide) (by decide)
    have h1 := fromShift 12352297 311 h0 (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact sourceConflict 311 3 5 h1 h5 (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) hSource3
  · have h0 := factor_of_eleven_power h h11 he hD (p := 5215669)
      prime_5215669 (by decide) (by decide)
    exact sourceConflict 5215669 5 2 h0 hTwoIn (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (five_from_two ha)
  · have h0 := factor_of_eleven_power h h11 he hD (p := 205069)
      (by norm_num) (by decide) (by decide)
    exact sourceConflict 205069 5 2 h0 hTwoIn (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (five_from_two ha)
  · have h0 := factor_of_eleven_power h h11 he hD (p := 5630533)
      prime_5630533 (by decide) (by decide)
    have h1 := fromShift 5630533 13 h0 (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact h13 (Nat.dvd_of_mem_primeFactors h1)
  · have h0 := factor_of_eleven_power h h11 he hD (p := 474169)
      (by norm_num) (by decide) (by decide)
    exact sourceConflict 474169 5 2 h0 hTwoIn (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (five_from_two ha)
  · have h0 := factor_of_eleven_power h h11 he hD (p := 2013541)
      prime_2013541 (by decide) (by decide)
    have h1 := fromShift 2013541 457 h0 (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    have h2 := fromShift 457 229 h1 (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact sourceConflict 229 5 2 h2 hTwoIn (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (five_from_two ha)
  · have h0 := factor_of_eleven_power h h11 he hD (p := 66169)
      (by norm_num) (by decide) (by decide)
    exact sourceConflict 66169 5 2 h0 hTwoIn (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (five_from_two ha)
  · have h0 := factor_of_eleven_power h h11 he hD (p := 16854757)
      prime_16854757 (by decide) (by decide)
    have h1 := fromShift 16854757 239 h0 (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact sourceConflict 239 3 5 h1 h5 (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) hSource3
  · have h0 := factor_of_eleven_power h h11 he hD (p := 79549)
      (by norm_num) (by decide) (by decide)
    exact squareConflict 79549 5 h0 (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide)
  · have h0 := factor_of_eleven_power h h11 he hD (p := 3567601)
      prime_3567601 (by decide) (by decide)
    have h1 := fromShift 3567601 1783801 h0 (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact sourceConflict 1783801 31 61 h1 h61 (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) hSource31
  · have h0 := factor_of_eleven_power h h11 he hD (p := 1088293)
      (by norm_num) (by decide) (by decide)
    have h1 := fromShift 1088293 263 h0 (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact sourceConflict 263 3 5 h1 h5 (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) hSource3
  · have h0 := factor_of_eleven_power h h11 he hD (p := 2073997)
      prime_2073997 (by decide) (by decide)
    have h1 := fromShift 2073997 28027 h0 (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact squareConflict 28027 7 h1 (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide)
  · have h0 := factor_of_eleven_power h h11 he hD (p := 52369)
      (by norm_num) (by decide) (by decide)
    exact sourceConflict 52369 5 2 h0 hTwoIn (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (five_from_two ha)
  · have h0 := factor_of_eleven_power h h11 he hD (p := 9248761)
      prime_9248761 (by decide) (by decide)
    have h1 := fromShift 9248761 4624381 h0 (by decide) (by decide)
      prime_4624381 (by decide) (by decide)
    have h2 := fromShift 4624381 330313 h1 (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    have h3 := fromShift 330313 317 h2 (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact sourceConflict 317 3 5 h3 h5 (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) hSource3
  · have h0 := factor_of_eleven_power h h11 he hD (p := 13477)
      (by norm_num) (by decide) (by decide)
    have h1 := fromShift 13477 23 h0 (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact sourceConflict 23 3 5 h1 h5 (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) hSource3
  · have h0 := factor_of_eleven_power h h11 he hD (p := 12983281)
      prime_12983281 (by decide) (by decide)
    have h1 := fromShift 12983281 13 h0 (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact h13 (Nat.dvd_of_mem_primeFactors h1)
  · have h0 := factor_of_eleven_power h h11 he hD (p := 11027293)
      prime_11027293 (by decide) (by decide)
    have h1 := fromShift 11027293 71 h0 (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact squareConflict 71 3 h1 (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide)
  · have h0 := factor_of_eleven_power h h11 he hD (p := 711757)
      (by norm_num) (by decide) (by decide)
    have h1 := fromShift 711757 23 h0 (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact sourceConflict 23 3 5 h1 h5 (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) hSource3


/-- The explicitly certified new half-exponent divisors are all excluded. -/
theorem excluded_additional_half_exponent_divisors {n : ℕ} (h : ProductPerfect n)
    (hUnique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : n.factorization 11 % 4 = 2) (ha : padicValNat 2 n % 4 = 2) (h13 : ¬ 13 ∣ n) :
    ∀ r ∈ extraExclusions, ¬ r ∣ n.factorization 11/2 := by
  intro r hr hD
  rcases Finset.mem_union.mp hr with hChain | hResidue
  · exact extra_chain_excluded h hUnique he ha h13 r hChain hD
  · obtain ⟨row,hRow,rfl⟩ := Finset.mem_image.mp hResidue
    obtain ⟨hMod,hOdd,hNo5,hNo11,hDiv⟩ := extra_residue_certificate row (List.mem_toFinset.mp hRow)
    exact excluded_by_residue_value h hUnique he ha hD hMod hOdd hNo5 hNo11 hDiv

/-- If the half-exponent is composite, both factors are at least 191. -/
theorem eleven_half_prime_or_large_exponent {n : ℕ} (h : ProductPerfect n)
    (hUnique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : n.factorization 11 % 4 = 2) (ha : padicValNat 2 n % 4 = 2)
    (he6 : 6 ≤ n.factorization 11) (h13 : ¬ 13 ∣ n) :
    (n.factorization 11/2).Prime ∨ 72962 ≤ n.factorization 11 := by
  let m := n.factorization 11/2
  have hm : 1 < m := by dsimp [m]; omega
  by_cases hPrime : m.Prime
  · exact Or.inl hPrime
  right
  obtain ⟨q,hq,hqD⟩ := Nat.exists_prime_and_dvd hm.ne'
  have hqLarge := eleven_half_prime_dvd_ge_191 h hUnique he ha h13 hq hqD
  obtain ⟨u,hU⟩ := hqD
  have hu : u ≠ 1 := by
    intro hu
    rw [hu,mul_one] at hU
    exact hPrime (hU.symm ▸ hq)
  have huPos : 0 < u := by
    by_contra! hu0
    rw [show u = 0 by omega,mul_zero] at hU
    omega
  obtain ⟨p,hp,hpD⟩ := Nat.exists_prime_and_dvd hu
  have hpm : p ∣ m := by rw [hU]; exact hpD.mul_left q
  have hpLarge := eleven_half_prime_dvd_ge_191 h hUnique he ha h13 hp hpm
  have huLarge := hpLarge.trans (Nat.le_of_dvd huPos hpD)
  have hMul : 191*191 ≤ m := by rw [hU]; exact Nat.mul_le_mul hqLarge huLarge
  dsimp [m] at hMul
  omega

/-- The only remaining exponents below 838 in this branch are 382 and 386. -/
theorem eleven_exponent_382_or_386_or_ge_838 {n : ℕ} (h : ProductPerfect n)
    (hUnique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : n.factorization 11 % 4 = 2) (ha : padicValNat 2 n % 4 = 2)
    (he6 : 6 ≤ n.factorization 11) (h13 : ¬ 13 ∣ n) :
    n.factorization 11 = 382 ∨ n.factorization 11 = 386 ∨ 838 ≤ n.factorization 11 := by
  by_cases hBound : 838 ≤ n.factorization 11
  · exact Or.inr (Or.inr hBound)
  let m := n.factorization 11/2
  have hM : m < 419 := by dsimp [m]; omega
  have hPrime : m.Prime := (eleven_half_prime_or_large_exponent h hUnique he ha he6 h13).resolve_right
    (by omega)
  have hLow := eleven_half_prime_dvd_ge_191 h hUnique he ha h13 hPrime (dvd_refl m)
  rcases prime_between_191_and_419 ⟨m,hM⟩ hPrime hLow with h191 | h193 | hEx
  · left
    change m = 191 at h191
    dsimp [m] at h191
    omega
  · right
    left
    change m = 193 at h193
    dsimp [m] at h193
    omega
  · exact False.elim (excluded_additional_half_exponent_divisors h hUnique he ha h13 m hEx (dvd_refl m))

/-- Arithmetic thresholds for the high-exponent case with the existing
weighted supply estimates. -/
theorem thresholds_from_exponent_838 {e a : ℕ} (he : 838 ≤ e) (ha : a % 4 = 2) :
    ((∃ t, e ≤ 1+2*t ∧ 83*t < 24*a) → 1450 ≤ a) ∧
      ((∃ t, e ≤ 1+t ∧ 83*t < 24*a) → 2898 ≤ a) := by
  constructor <;> rintro ⟨t,ht,hA⟩ <;> omega

#print axioms thresholds_from_exponent_838
#print axioms excluded_additional_half_exponent_divisors
#print axioms eleven_half_prime_or_large_exponent
#print axioms eleven_exponent_382_or_386_or_ge_838

end Erdos1052ElevenExponentExclusions
