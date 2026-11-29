import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1
import Mathlib

/-! Exact modular and primality certificates for the four shallow depths.
The Lucas witness 29 for depth 7 also appears in proxical's PR 51039.
-/

namespace Erdos1052ThinDepth

def AllowedSmall (q : ℕ) : Prop :=
  q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967

def Obstruction (k p q : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧
    p ∣ 65537 ^ (2 ^ k) + 1 ∧ ¬ 2 ^ (k + 16) ∣ p - 1 ∧
    q ∣ p + 1 ∧ q < 5057 ∧ ¬ AllowedSmall q

private theorem kernel_div {p k : ℕ}
    (zero : (65537 : ZMod p) ^ (2 ^ k) + 1 = 0) :
    p ∣ 65537 ^ (2 ^ k) + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  push_cast
  exact zero

theorem depth_4 : Obstruction 4 4365089 17 := by
  refine ⟨(by norm_num), by decide, by norm_num, by decide, ?_, by decide,
    by decide, by decide, by simp [AllowedSmall]⟩
  apply kernel_div
  change (65537 : ZMod 4365089) ^ 16 + 1 = 0
  reduce_mod_char

private theorem prime_14379237889 : Nat.Prime 14379237889 := by
  refine lucas_primality 14379237889 (29 : ZMod 14379237889) (by reduce_mod_char)
    (fun q hq hd => ?_)
  rw [show 14379237889 - 1 = [2^9, 3^1, 23^1, 191^1, 2131^1].prod by decide] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889) ^ 7189618944 ≠ 1
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889) ^ 4793079296 ≠ 1
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889) ^ 625184256 ≠ 1
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 191)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889) ^ 75283968 ≠ 1
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2131)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889) ^ 6747648 ≠ 1
    reduce_mod_char
    decide

theorem depth_7 : Obstruction 7 14379237889 83 := by
  refine ⟨prime_14379237889, by decide, by norm_num, by decide, ?_, by decide,
    by decide, by decide, by simp [AllowedSmall]⟩
  apply kernel_div
  change (65537 : ZMod 14379237889) ^ 128 + 1 = 0
  reduce_mod_char

private theorem prime_2478250459649 : Nat.Prime 2478250459649 := by
  refine lucas_primality 2478250459649 (3 : ZMod 2478250459649) (by reduce_mod_char)
    (fun q hq hd => ?_)
  rw [show 2478250459649 - 1 = [2^9, 47^1, 241^1, 427327^1].prod by decide] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 2478250459649) ^ 1239125229824 ≠ 1
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 47)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 2478250459649) ^ 52728733184 ≠ 1
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 241)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 2478250459649) ^ 10283196928 ≠ 1
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 427327)).mp
      (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 2478250459649) ^ 5799424 ≠ 1
    reduce_mod_char
    decide

theorem depth_8 : Obstruction 8 2478250459649 163 := by
  refine ⟨prime_2478250459649, by decide, by norm_num, by decide, ?_, by decide,
    by decide, by decide, by simp [AllowedSmall]⟩
  apply kernel_div
  change (65537 : ZMod 2478250459649) ^ 256 + 1 = 0
  reduce_mod_char

theorem depth_9 : Obstruction 9 70657 103 := by
  refine ⟨(by norm_num), by decide, by norm_num, by decide, ?_, by decide,
    by decide, by decide, by simp [AllowedSmall]⟩
  apply kernel_div
  change (65537 : ZMod 70657) ^ 512 + 1 = 0
  reduce_mod_char

end Erdos1052ThinDepth

/- A low-window divisor is simple. A forbidden odd divisor of its
successor then contradicts the registered small-support hypothesis. -/
namespace Erdos1052ThinDepth

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1

private theorem odd_dvd_of_dvd_twice {p n : ℕ} (prime : p.Prime) (odd : p ≠ 2)
    (divides : p ∣ 2 * n) : p ∣ n :=
  (prime.dvd_mul.mp divides).resolve_left
    (fun h => odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h))

theorem excluded_depth {n k p q : ℕ} {S : Finset ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (small : ∀ r, r.Prime → r ∣ n → r < 5057 → AllowedSmall r)
    (seed : 65537 ∈ S) (depth : padicValNat 2 (n.factorization 65537) = k)
    (high : ∀ r ∈ S, r ∣ 65537 ^ (2 ^ k) + 1 → 2 ^ (k + 16) ∣ r - 1)
    (bad : Obstruction k p q) : False := by
  obtain ⟨pp, pp2, qp, qp2, part, low, next, short, forbidden⟩ := bad
  have balance := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul perfect
  have core := fermat_component perfect.2.ne' (by norm_num)
    ((repeated 65537).mp seed).2.2 balance
  rw [depth] at core
  have pn : p ∣ n := odd_dvd_of_dvd_twice pp pp2 (part.trans core)
  have pos := pp.factorization_pos_of_dvd perfect.2.ne' pn
  have simple : n.factorization p = 1 := by
    by_contra! another
    have hd := (pp.pow_dvd_iff_le_factorization perfect.2.ne').mpr
      (show 2 ≤ n.factorization p by omega)
    exact low (high p ((repeated p).mpr ⟨pp, pp2, hd⟩) part)
  have mem := Nat.mem_primeFactors.mpr ⟨pp, pn, perfect.2.ne'⟩
  have component := Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) mem
  rw [balance, simple, pow_one, add_comm 1 p] at component
  exact forbidden (small q qp (odd_dvd_of_dvd_twice qp qp2 (next.trans component)) short)

theorem depth_ge_ten {n : ℕ} {S : Finset ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (small : ∀ r, r.Prime → r ∣ n → r < 5057 → AllowedSmall r)
    (seed : 65537 ∈ S) (sixteen : 16 ∣ n.factorization 65537)
    (skip5 : n.factorization 65537 % 64 ≠ 32)
    (skip6 : n.factorization 65537 % 128 ≠ 64) :
    let k := padicValNat 2 (n.factorization 65537)
    (∀ r ∈ S, r ∣ 65537 ^ (2 ^ k) + 1 → 2 ^ (k + 16) ∣ r - 1) → 10 ≤ k := by
  let e := n.factorization 65537
  let k := padicValNat 2 e
  change (∀ r ∈ S, r ∣ 65537 ^ (2 ^ k) + 1 → 2 ^ (k + 16) ∣ r - 1) → 10 ≤ k
  intro high
  have pp := ((repeated 65537).mp seed).1
  have pdiv := (dvd_pow_self 65537 (by decide : 2 ≠ 0)).trans
    ((repeated 65537).mp seed).2.2
  have ep : e ≠ 0 := (pp.factorization_pos_of_dvd perfect.2.ne' pdiv).ne'
  have factor : e.factorization 2 = k := Nat.factorization_def e Nat.prime_two
  have div_iff (j : ℕ) : 2 ^ j ∣ e ↔ j ≤ k := by
    rw [← factor]
    exact Nat.prime_two.pow_dvd_iff_le_factorization ep
  have four := (div_iff 4).mp (show 2 ^ 4 ∣ e from sixteen)
  by_contra! below
  have cases : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  have exclude {j p q : ℕ} (kj : k = j) (bad : Obstruction j p q) : False := by
    apply excluded_depth perfect repeated small seed kj _ bad
    simpa only [← kj] using high
  rcases cases with h | h | h | h | h | h
  · exact exclude h depth_4
  · have h32 : 32 ∣ e := (div_iff 5).mpr h.ge
    have h64 : ¬ 64 ∣ e := fun d => by
      have c := (div_iff 6).mp d
      omega
    exact skip5 (show e % 64 = 32 by omega)
  · have h64 : 64 ∣ e := (div_iff 6).mpr h.ge
    have h128 : ¬ 128 ∣ e := fun d => by
      have c := (div_iff 7).mp d
      omega
    exact skip6 (show e % 128 = 64 by omega)
  · exact exclude h depth_7
  · exact exclude h depth_8
  · exact exclude h depth_9

end Erdos1052ThinDepth

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro n perfect S repeated small seed sixteen skip5 skip6
  exact Erdos1052ThinDepth.depth_ge_ten perfect repeated small seed sixteen skip5 skip6
