import CrossValuation
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-!
# The unitary product and the two coupled valuations
-/

open scoped BigOperators

namespace Erdos1052Fermat128

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.Erdos1052H2H1
  (component_dvd lift_odd_dvd mod_mul_two_pow)

def componentValuation (n r q : ℕ) : ℕ :=
  (1 + q ^ n.factorization q).factorization r

def externalPrimes (n : ℕ) : Finset ℕ :=
  ((n.primeFactors.erase 2).erase 65537).erase 14379237889

def externalValuation (n r : ℕ) : ℕ :=
  ∑ q ∈ externalPrimes n, componentValuation n r q

private theorem balance {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (hr2 : r ≠ 2) :
    n.factorization r = ∑ p ∈ n.primeFactors, componentValuation n r p := by
  have h := congrArg (fun t : ℕ => t.factorization r)
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  change (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization r =
    (2 * n).factorization r at h
  have nz (p : ℕ) (_ : p ∈ n.primeFactors) : 1 + p ^ n.factorization p ≠ 0 := by omega
  have nodiv : ¬ r ∣ 2 := fun hd => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)
  rw [Nat.factorization_prod nz, Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nodiv, zero_add] at h
  exact h.symm

private theorem sum_three_erases {P : Finset ℕ} (f : ℕ → ℕ) {x y z : ℕ}
    (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (hyx : y ≠ x) (hzx : z ≠ x) (hzy : z ≠ y) :
    (∑ p ∈ P, f p) = f x + f y + f z +
      ∑ p ∈ ((P.erase x).erase y).erase z, f p := by
  have eY := Finset.mem_erase.mpr ⟨hyx, hy⟩
  have eZ := Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hz⟩⟩
  rw [← Finset.sum_erase_add _ f hx, ← Finset.sum_erase_add _ f eY,
    ← Finset.sum_erase_add _ f eZ]
  ac_rfl

private theorem three_terms {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∣ n) (hF : 65537 ∣ n) (hQ : 14379237889 ∣ n) :
    (∑ p ∈ n.primeFactors, componentValuation n r p) =
      componentValuation n r 2 + componentValuation n r 65537 +
        componentValuation n r 14379237889 + externalValuation n r := by
  have m2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn.2.ne'⟩
  have mF := Nat.mem_primeFactors.mpr ⟨prime_F, hF, hn.2.ne'⟩
  have mQ := Nat.mem_primeFactors.mpr ⟨prime_Q, hQ, hn.2.ne'⟩
  exact sum_three_erases (componentValuation n r) m2 mF mQ (by decide) (by decide) (by decide)

private theorem self_term_zero {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hd : p ∣ n) :
    componentValuation n p p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  have pos := hp.factorization_pos_of_dvd hn hd
  intro bad
  have power : p ∣ p ^ n.factorization p := dvd_pow_self _ pos.ne'
  exact hp.not_dvd_one ((Nat.dvd_add_left power).mp bad)

theorem component_equations {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 32 = 16) (hE : n.factorization 65537 % 256 = 128)
    (hF : 65537 ∣ n) (hQ : 14379237889 ∣ n) :
    n.factorization 65537 = 1 + padicValNat 65537 (padicValNat 2 n) +
      (14379237889 ^ n.factorization 14379237889 + 1).factorization 65537 +
      externalValuation n 65537 ∧
    n.factorization 14379237889 = 1 + padicValNat 14379237889 (n.factorization 65537) +
      externalValuation n 14379237889 := by
  have h2 := dvd_of_one_le_padicValNat (p := 2) (n := n) (by omega)
  constructor
  · rw [balance hn prime_F (by decide), three_terms hn h2 hF hQ,
      self_term_zero prime_F hn.2.ne' hF, add_zero]
    unfold componentValuation
    rw [Nat.factorization_def n Nat.prime_two, Nat.add_comm 1 (2 ^ padicValNat 2 n),
      two_to_F_valuation ha, Nat.add_comm 1 (14379237889 ^ n.factorization 14379237889)]
  · rw [balance hn prime_Q (by decide), three_terms hn h2 hF hQ,
      self_term_zero prime_Q hn.2.ne' hQ, add_zero]
    unfold componentValuation
    rw [Nat.factorization_def n Nat.prime_two, Nat.add_comm 1 (2 ^ padicValNat 2 n),
      Nat.factorization_eq_zero_of_not_dvd (Q_not_from_two _), zero_add,
      Nat.add_comm 1 (65537 ^ n.factorization 65537), F_to_Q_valuation hE]

theorem exponent_one {n q : ℕ} {S : Finset ℕ}
    (hn : n ≠ 0) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ n) (notS : q ∉ S) :
    n.factorization q = 1 := by
  have lo := hq.factorization_pos_of_dvd hn hd
  have hi : ¬ 2 ≤ n.factorization q := fun h =>
    notS ((hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn).mpr h⟩)
  omega

theorem repeated_due_to_fixed_supplier {n p q r : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x ∈ S ↔ x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n)
    (hp : p.Prime) (hpd : p ∣ n) (hpExp : n.factorization p = 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqd : q ∣ n) (hpq : p ≠ q)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrS : r ∉ S)
    (hpSup : r ∣ p + 1) (hqSup : r ∣ q + 1) : q ∈ S := by
  by_contra q_not_S
  have qExp := exponent_one hn.2.ne' hS hq hq2 hqd q_not_S
  let f (x : ℕ) := 1 + x ^ n.factorization x
  have p_mem := Nat.mem_primeFactors.mpr ⟨hp, hpd, hn.2.ne'⟩
  have q_mem : q ∈ n.primeFactors.erase p :=
    Finset.mem_erase.mpr ⟨Ne.symm hpq, Nat.mem_primeFactors.mpr ⟨hq, hqd, hn.2.ne'⟩⟩
  have supply_p : r ∣ f p := by dsimp [f]; simpa [hpExp, Nat.add_comm] using hpSup
  have supply_q : r ∣ f q := by dsimp [f]; simpa [qExp, Nat.add_comm] using hqSup
  have sq_dvd_components : r ^ 2 ∣ ∏ x ∈ n.primeFactors, f x := by
    rw [← Finset.mul_prod_erase _ _ p_mem, ← Finset.mul_prod_erase _ _ q_mem, ← mul_assoc]
    rw [pow_two]
    exact (Nat.mul_dvd_mul supply_p supply_q).trans (dvd_mul_right _ _)
  change r ^ 2 ∣ ∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x) at sq_dvd_components
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at sq_dvd_components
  have coprime : (r ^ 2).Coprime 2 := ((hr.coprime_iff_not_dvd.mpr fun h =>
    hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))).pow_left _
  have square : r ^ 2 ∣ n := coprime.dvd_of_dvd_mul_left sq_dvd_components
  exact hrS ((hS r).mpr ⟨hr, hr2, square⟩)

theorem period_divisor {n b p d k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hbase : b.Prime) (hbd : b ∣ n) (hk : ∃ r, k = 2 ^ r)
    (hmod : n.factorization b % (2 * k) = k) (hd : d % 2 = 1)
    (hprime : p.Prime) (hneq : p ≠ 2) (hit : p ∣ b ^ (k * d) + 1)
    (divisible : d ∣ n.factorization b) : p ∣ n :=
  component_dvd hn hbase hbd hprime hneq (lift_odd_dvd (mod_mul_two_pow hk hmod hd divisible) hit)

theorem forbid_period {n b p d k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hbase : b.Prime) (hbd : b ∣ n) (hk : ∃ r, k = 2 ^ r)
    (hmod : n.factorization b % (2 * k) = k) (hd : d % 2 = 1)
    (hprime : p.Prime) (hneq : p ≠ 2) (hit : p ∣ b ^ (k * d) + 1)
    (absent : ¬ p ∣ n) : ¬ d ∣ n.factorization b :=
  fun divisible => absent (period_divisor hn hbase hbd hk hmod hd hprime hneq hit divisible)

theorem prime_Q_forced {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hF : 65537 ∣ n) (hE : n.factorization 65537 % 256 = 128) :
    14379237889 ∣ n :=
  component_dvd hn prime_F hF prime_Q (by decide)
    (lift_odd_dvd (d := 128) hE Q_dvd_F_component)

private theorem exclusion_at_Q {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hQ : 14379237889 ∣ n) (hp : p.Prime) (hp2 : p ≠ 2)
    (hit : p ∣ 14379237889 ^ d + 1) (absent : ¬ p ∣ n) :
    n.factorization 14379237889 % (2 * d) ≠ d := fun eq =>
  absent (component_dvd hn prime_Q hQ hp hp2 (lift_odd_dvd eq hit))

theorem Q_exponent_multiple_sixteen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hQ : 14379237889 ∣ n)
    (h83 : ¬ 83 ∣ n) (h613 : ¬ 613 ∣ n) (h17 : ¬ 17 ∣ n) (h193 : ¬ 193 ∣ n) :
    16 ∣ n.factorization 14379237889 := by
  have e1 := exclusion_at_Q (d := 1) hn hQ (by norm_num : Nat.Prime 83) (by decide)
    (modular_dvd (p := 83) (b := 14379237889) (e := 1) (by reduce_mod_char)) h83
  have e2 := exclusion_at_Q (d := 2) hn hQ (by norm_num : Nat.Prime 613) (by decide)
    (modular_dvd (p := 613) (b := 14379237889) (e := 2) (by reduce_mod_char)) h613
  have e4 := exclusion_at_Q (d := 4) hn hQ (by norm_num : Nat.Prime 17) (by decide)
    (modular_dvd (p := 17) (b := 14379237889) (e := 4) (by reduce_mod_char)) h17
  have e8 := exclusion_at_Q (d := 8) hn hQ (by norm_num : Nat.Prime 193) (by decide)
    (modular_dvd (p := 193) (b := 14379237889) (e := 8) (by reduce_mod_char)) h193
  omega

private theorem Qhit32 : 2753 ∣ (14379237889 : ℕ) ^ 32 + 1 :=
  modular_dvd (p := 2753) (b := 14379237889) (e := 32) (by reduce_mod_char)

private theorem Qhit128 : 257 ∣ (14379237889 : ℕ) ^ 128 + 1 :=
  modular_dvd (p := 257) (b := 14379237889) (e := 128) (by reduce_mod_char)

private theorem Qhit256 : 13313 ∣ (14379237889 : ℕ) ^ 256 + 1 :=
  modular_dvd (p := 13313) (b := 14379237889) (e := 256) (by reduce_mod_char)

set_option maxRecDepth 8000 in
theorem Q_three_binary_exclusions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hQ : 14379237889 ∣ n) (h2753 : ¬ 2753 ∣ n) (h257 : ¬ 257 ∣ n) (h13313 : ¬ 13313 ∣ n) :
    n.factorization 14379237889 % 64 ≠ 32 ∧ n.factorization 14379237889 % 256 ≠ 128 ∧
      n.factorization 14379237889 % 512 ≠ 256 :=
  ⟨exclusion_at_Q (d := 32) hn hQ (by norm_num) (by decide) Qhit32 h2753,
    exclusion_at_Q (d := 128) hn hQ (by norm_num) (by decide) Qhit128 h257,
    exclusion_at_Q (d := 256) hn hQ (by norm_num) (by decide) Qhit256 h13313⟩

theorem external_minimum {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 32 = 16) (hE : n.factorization 65537 % 256 = 128)
    (hF : 65537 ∣ n) (hQ : 14379237889 ∣ n)
    (hD : 16 ≤ n.factorization 14379237889)
    (hcap : padicValNat 65537 (padicValNat 2 n) ≤ 119) :
    23 ≤ externalValuation n 65537 + externalValuation n 14379237889 := by
  obtain ⟨eqF, eqQ⟩ := component_equations hn ha hE hF hQ
  have h := joint_external_supply hD (k := 128) (by omega) (by decide) eqF eqQ
  omega

#print axioms component_equations
#print axioms repeated_due_to_fixed_supplier
#print axioms forbid_period
#print axioms prime_Q_forced
#print axioms Q_exponent_multiple_sixteen
#print axioms Q_three_binary_exclusions
#print axioms external_minimum

end Erdos1052Fermat128
