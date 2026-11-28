import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

/-!
# Prime-divisor exclusions for the repeated-11 exponent

Each certificate starts with a prime divisor of 11^(2r)+1. Simple
successor components then give two sources for one simple prime.
-/

namespace Erdos1052ElevenExponentExclusions

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect exists_prime_mod3 zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src fact2_eq two_src)

private theorem factor_of_component {n q p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 1 + q ^ n.factorization q) : p ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hp, dvd_of_dvd_two_mul (cop2 hp hp2) (dvd_two_mul_of_src h hq hd), h.2.ne'⟩

private theorem factor_of_eleven_power {n r p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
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

private theorem duplicate_simple_source {n q r p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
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

private theorem prime_from_lucas_list {p : ℕ} (a : ZMod p) (fac : List (ℕ × ℕ))
    (hProduct : p - 1 = (fac.map (fun q => q.1 ^ q.2)).prod)
    (hPrime : ∀ q ∈ fac, q.1.Prime) (hOne : a ^ (p - 1) = 1)
    (hNotOne : ∀ q ∈ fac, a ^ ((p - 1) / q.1) ≠ 1) : p.Prime := by
  refine lucas_primality p a hOne ?_
  intro r hr hd
  rw [hProduct] at hd
  obtain ⟨v, hv, hDiv⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
  have hEq := (Nat.prime_dvd_prime_iff_eq hr (hPrime q hq)).mp (hr.dvd_of_dvd_pow hDiv)
  rw [hEq]
  exact hNotOne q hq

private theorem prime_212601841 : Nat.Prime 212601841 := by
  apply prime_from_lucas_list (34 : ZMod 212601841) [(2, 4), (3, 1), (5, 1), (11, 2), (7321, 1)]
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rw [show (212601841 - 1 : ℕ) = 212601840 by decide]
    reduce_mod_char
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · change (34 : ZMod 212601841) ^ ((212601841 - 1) / 2) ≠ 1
      rw [show (212601841 - 1 : ℕ) / 2 = 106300920 by decide]
      have h : (34 : ZMod 212601841) ^ 106300920 = ((212601840 : ℕ) : ZMod 212601841) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (34 : ZMod 212601841) ^ ((212601841 - 1) / 3) ≠ 1
      rw [show (212601841 - 1 : ℕ) / 3 = 70867280 by decide]
      have h : (34 : ZMod 212601841) ^ 70867280 = ((112283286 : ℕ) : ZMod 212601841) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (34 : ZMod 212601841) ^ ((212601841 - 1) / 5) ≠ 1
      rw [show (212601841 - 1 : ℕ) / 5 = 42520368 by decide]
      have h : (34 : ZMod 212601841) ^ 42520368 = ((1757040 : ℕ) : ZMod 212601841) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (34 : ZMod 212601841) ^ ((212601841 - 1) / 11) ≠ 1
      rw [show (212601841 - 1 : ℕ) / 11 = 19327440 by decide]
      have h : (34 : ZMod 212601841) ^ 19327440 = ((11021153 : ℕ) : ZMod 212601841) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (34 : ZMod 212601841) ^ ((212601841 - 1) / 7321) ≠ 1
      rw [show (212601841 - 1 : ℕ) / 7321 = 29040 by decide]
      have h : (34 : ZMod 212601841) ^ 29040 = ((82352422 : ℕ) : ZMod 212601841) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)

private theorem prime_9768997162071483134919121 : Nat.Prime 9768997162071483134919121 := by
  apply prime_from_lucas_list (47 : ZMod 9768997162071483134919121) [(2, 4), (3, 2), (5, 1), (7, 1), (11, 2), (13, 1), (19, 1), (37, 1), (1117, 1), (7321, 1), (10657, 1), (20113, 1)]
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rw [show (9768997162071483134919121 - 1 : ℕ) = 9768997162071483134919120 by decide]
    reduce_mod_char
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (47 : ZMod 9768997162071483134919121) ^ ((9768997162071483134919121 - 1) / 2) ≠ 1
      rw [show (9768997162071483134919121 - 1 : ℕ) / 2 = 4884498581035741567459560 by decide]
      have h : (47 : ZMod 9768997162071483134919121) ^ 4884498581035741567459560 = ((9768997162071483134919120 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (47 : ZMod 9768997162071483134919121) ^ ((9768997162071483134919121 - 1) / 3) ≠ 1
      rw [show (9768997162071483134919121 - 1 : ℕ) / 3 = 3256332387357161044973040 by decide]
      have h : (47 : ZMod 9768997162071483134919121) ^ 3256332387357161044973040 = ((7899993115211040913757008 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (47 : ZMod 9768997162071483134919121) ^ ((9768997162071483134919121 - 1) / 5) ≠ 1
      rw [show (9768997162071483134919121 - 1 : ℕ) / 5 = 1953799432414296626983824 by decide]
      have h : (47 : ZMod 9768997162071483134919121) ^ 1953799432414296626983824 = ((4288589357619617798532537 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (47 : ZMod 9768997162071483134919121) ^ ((9768997162071483134919121 - 1) / 7) ≠ 1
      rw [show (9768997162071483134919121 - 1 : ℕ) / 7 = 1395571023153069019274160 by decide]
      have h : (47 : ZMod 9768997162071483134919121) ^ 1395571023153069019274160 = ((5639828303218323577090712 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (47 : ZMod 9768997162071483134919121) ^ ((9768997162071483134919121 - 1) / 11) ≠ 1
      rw [show (9768997162071483134919121 - 1 : ℕ) / 11 = 888090651097407557719920 by decide]
      have h : (47 : ZMod 9768997162071483134919121) ^ 888090651097407557719920 = ((5667525756806391231117949 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (47 : ZMod 9768997162071483134919121) ^ ((9768997162071483134919121 - 1) / 13) ≠ 1
      rw [show (9768997162071483134919121 - 1 : ℕ) / 13 = 751461320159344856532240 by decide]
      have h : (47 : ZMod 9768997162071483134919121) ^ 751461320159344856532240 = ((9768997162071483134919000 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (47 : ZMod 9768997162071483134919121) ^ ((9768997162071483134919121 - 1) / 19) ≠ 1
      rw [show (9768997162071483134919121 - 1 : ℕ) / 19 = 514157745372183322890480 by decide]
      have h : (47 : ZMod 9768997162071483134919121) ^ 514157745372183322890480 = ((8391621420337878860801996 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (47 : ZMod 9768997162071483134919121) ^ ((9768997162071483134919121 - 1) / 37) ≠ 1
      rw [show (9768997162071483134919121 - 1 : ℕ) / 37 = 264026950326256300943760 by decide]
      have h : (47 : ZMod 9768997162071483134919121) ^ 264026950326256300943760 = ((6648229900347126192264501 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (47 : ZMod 9768997162071483134919121) ^ ((9768997162071483134919121 - 1) / 1117) ≠ 1
      rw [show (9768997162071483134919121 - 1 : ℕ) / 1117 = 8745744997378230201360 by decide]
      have h : (47 : ZMod 9768997162071483134919121) ^ 8745744997378230201360 = ((3920510348259009007446105 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (47 : ZMod 9768997162071483134919121) ^ ((9768997162071483134919121 - 1) / 7321) ≠ 1
      rw [show (9768997162071483134919121 - 1 : ℕ) / 7321 = 1334380161463117488720 by decide]
      have h : (47 : ZMod 9768997162071483134919121) ^ 1334380161463117488720 = ((4597432791321002881498076 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (47 : ZMod 9768997162071483134919121) ^ ((9768997162071483134919121 - 1) / 10657) ≠ 1
      rw [show (9768997162071483134919121 - 1 : ℕ) / 10657 = 916674219956036702160 by decide]
      have h : (47 : ZMod 9768997162071483134919121) ^ 916674219956036702160 = ((956146248113630261545971 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (47 : ZMod 9768997162071483134919121) ^ ((9768997162071483134919121 - 1) / 20113) ≠ 1
      rw [show (9768997162071483134919121 - 1 : ℕ) / 20113 = 485705621342986284240 by decide]
      have h : (47 : ZMod 9768997162071483134919121) ^ 485705621342986284240 = ((5059379444110412523008726 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)

private theorem prime_1990415149 : Nat.Prime 1990415149 := by
  apply prime_from_lucas_list (2 : ZMod 1990415149) [(2, 2), (3, 1), (17, 1), (19, 1), (37, 1), (13879, 1)]
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rw [show (1990415149 - 1 : ℕ) = 1990415148 by decide]
    reduce_mod_char
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 1990415149) ^ ((1990415149 - 1) / 2) ≠ 1
      rw [show (1990415149 - 1 : ℕ) / 2 = 995207574 by decide]
      have h : (2 : ZMod 1990415149) ^ 995207574 = ((1990415148 : ℕ) : ZMod 1990415149) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (2 : ZMod 1990415149) ^ ((1990415149 - 1) / 3) ≠ 1
      rw [show (1990415149 - 1 : ℕ) / 3 = 663471716 by decide]
      have h : (2 : ZMod 1990415149) ^ 663471716 = ((1808661697 : ℕ) : ZMod 1990415149) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (2 : ZMod 1990415149) ^ ((1990415149 - 1) / 17) ≠ 1
      rw [show (1990415149 - 1 : ℕ) / 17 = 117083244 by decide]
      have h : (2 : ZMod 1990415149) ^ 117083244 = ((1355872713 : ℕ) : ZMod 1990415149) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (2 : ZMod 1990415149) ^ ((1990415149 - 1) / 19) ≠ 1
      rw [show (1990415149 - 1 : ℕ) / 19 = 104758692 by decide]
      have h : (2 : ZMod 1990415149) ^ 104758692 = ((1294032849 : ℕ) : ZMod 1990415149) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (2 : ZMod 1990415149) ^ ((1990415149 - 1) / 37) ≠ 1
      rw [show (1990415149 - 1 : ℕ) / 37 = 53795004 by decide]
      have h : (2 : ZMod 1990415149) ^ 53795004 = ((644719483 : ℕ) : ZMod 1990415149) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (2 : ZMod 1990415149) ^ ((1990415149 - 1) / 13879) ≠ 1
      rw [show (1990415149 - 1 : ℕ) / 13879 = 143412 by decide]
      have h : (2 : ZMod 1990415149) ^ 143412 = ((1794969346 : ℕ) : ZMod 1990415149) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
/-- These primes cannot divide half the exponent of the sole repeated odd
prime 11 in the branch a=2 mod 4 and e=2 mod 4. -/
theorem excluded_half_exponent_divisors
    {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hUnique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : n.factorization 11 % 4 = 2) (ha : padicValNat 2 n % 4 = 2) (h13 : ¬ 13 ∣ n) :
    ∀ r ∈ ({3, 5, 11, 13, 19, 23, 61, 89, 113, 127, 131, 137, 139, 149, 163} : Finset ℕ),
      ¬ r ∣ n.factorization 11 / 2 := by
  have h11 : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by norm_num, (dvd_pow_self 11 (by decide : (2 : ℕ) ≠ 0)).trans ((hUnique 11).mpr rfl).2.2, h.2.ne'⟩
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, h.2.ne'⟩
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
  intro r hr hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

/-- Candidate divisors obtained from the public factorizations, checked below
by direct divisibility and congruence. No primality certificate is needed. -/
def residueWitnesses : List (ℕ × ℕ) :=
  [(7, 29), (17, 137), (29, 32637413),
    (31, 4311672901046383796549), (37, 149), (41, 2789),
    (43, 173), (47, 6678701), (53, 410982353),
    (59, 1291321673), (67, 47271776033), (71, 6896695512898403271082223952161993974407591311981),
    (73, 293), (79, 2325820989287069), (83, 4331273),
    (103, 1820248831453728903079155734889112351429153639197869), (109, 90833189), (151, 611699189)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem residue_certificate : ∀ row ∈ residueWitnesses,
    row.2 % 3 = 2 ∧ ¬ 2 ∣ row.2 ∧ ¬ 5 ∣ row.2 ∧ ¬ 11 ∣ row.2 ∧
      row.2 ∣ 1 + 11 ^ (2 * row.1) := by
  decide

/-- A divisor equal to two modulo three forces a new simple supplier of
three. The divisor itself may be composite. -/
theorem excluded_by_residue_witness
    {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hUnique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : n.factorization 11 % 4 = 2) (ha : padicValNat 2 n % 4 = 2) :
    ∀ row ∈ residueWitnesses, ¬ row.1 ∣ n.factorization 11 / 2 := by
  intro row hRow heDiv
  obtain ⟨hMod, hOdd, hNo5, hNo11, hDiv⟩ := residue_certificate row hRow
  obtain ⟨q, hq, hqD, hqMod⟩ := exists_prime_mod3 _ hMod
  have hq2 : q ≠ 2 := fun h => hOdd (h ▸ hqD)
  have hq5 : q ≠ 5 := fun h => hNo5 (h ▸ hqD)
  have hq11 : q ≠ 11 := fun h => hNo11 (h ▸ hqD)
  have h11 : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by norm_num, (dvd_pow_self 11 (by decide : (2 : ℕ) ≠ 0)).trans ((hUnique 11).mpr rfl).2.2, h.2.ne'⟩
  have hqIn := factor_of_eleven_power h h11 he heDiv hq hq2 (hqD.trans hDiv)
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, h.2.ne'⟩
  have h5 := factor_of_component h h2 Nat.prime_five (by decide) (five_from_two ha)
  obtain ⟨_, hSimple⟩ := simple_of_unique_repeated h.2.ne' hUnique
  apply duplicate_simple_source h hUnique Nat.prime_three (by decide) (by decide) hqIn h5 hq5
  · rw [hSimple q hqIn hq2 hq11, pow_one]
    apply Nat.dvd_iff_mod_eq_zero.mpr
    rw [Nat.add_mod, hqMod]
  · rw [hSimple 5 h5 (by decide) (by decide), pow_one]
    decide

set_option maxRecDepth 4096 in
private theorem prime_below_97_cases : ∀ q : Fin 97, q.val.Prime → q.val ≠ 2 →
    q.val ∈ ({3, 5, 11, 13, 19, 23, 61, 89, 113, 127, 131, 137, 139, 149, 163} : Finset ℕ) ∨
      ∃ row ∈ residueWitnesses, q.val = row.1 := by
  decide

/-- In the repeated-11 branch every prime divisor of the odd half-exponent
is at least 97, so the exponent is at least 194. -/
theorem eleven_exponent_ge_194
    {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hUnique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : n.factorization 11 % 4 = 2) (ha : padicValNat 2 n % 4 = 2)
    (he6 : 6 ≤ n.factorization 11) (h13 : ¬ 13 ∣ n) :
    194 ≤ n.factorization 11 := by
  by_contra! hSmallE
  let e := n.factorization 11 / 2
  have hLarge : 1 < e := by dsimp [e]; omega
  have hE : Odd e := Nat.odd_iff.mpr (by dsimp [e]; omega)
  obtain ⟨q, hq, hqD⟩ := Nat.exists_prime_and_dvd hLarge.ne'
  have hqLe := Nat.le_of_dvd (by omega : 0 < e) hqD
  have hqLt : q < 97 := by dsimp [e] at hqLe; omega
  have hq2 : q ≠ 2 := fun heq => (Nat.not_even_iff_odd.mpr hE)
    (even_iff_two_dvd.mpr (heq ▸ hqD))
  rcases prime_below_97_cases ⟨q, hqLt⟩ hq hq2 with hqE | ⟨row, hRow, hr⟩
  · exact excluded_half_exponent_divisors h hUnique he ha h13 _ hqE hqD
  · exact excluded_by_residue_witness h hUnique he ha row hRow (hr ▸ hqD)

#print axioms excluded_half_exponent_divisors
#print axioms excluded_by_residue_witness
#print axioms eleven_exponent_ge_194
#print axioms prime_212601841
#print axioms prime_9768997162071483134919121
#print axioms prime_1990415149

end Erdos1052ElevenExponentExclusions
