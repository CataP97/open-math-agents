import BinaryShell

/-! Small integer arithmetic for a verified prime obstruction. -/

namespace Erdos396FirstShell

open Finset

def legendre (p n : ℕ) : ℕ := ∑ i ∈ Ico 1 (Nat.log p n + 1), n / p ^ i

theorem legendre_eq_factorization (p n : ℕ) (hp : p.Prime) :
    legendre p n = n.factorial.factorization p :=
  (Nat.factorization_factorial hp (Nat.lt_succ_self _)).symm

theorem full_divisibility_needs_width {n w : ℕ} (h : n.descFactorial w ∣ n.centralBinom) :
    w ≤ n := by
  by_contra! short
  rw [Nat.descFactorial_of_lt short, zero_dvd_iff] at h
  exact Nat.centralBinom_ne_zero n h

theorem prime_val_le_of_dvd {p a b : ℕ} (hp : p.Prime) (hb : b ≠ 0) (h : a ∣ b) :
    a.factorization p ≤ b.factorization p :=
  (hp.pow_dvd_iff_le_factorization hb).mp ((Nat.ordProj_dvd a p).trans h)

theorem legendre_failure {p n w : ℕ} (hp : p.Prime) (h : w ≤ n)
    (less : legendre p (2 * n) + legendre p (n - w) < 3 * legendre p n) :
    ¬ n.descFactorial w ∣ n.centralBinom := by
  intro div
  have hn := Nat.factorial_ne_zero n
  have hC := Nat.centralBinom_ne_zero n
  have hD := (Nat.descFactorial_pos.mpr h).ne'
  have central : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    have eq := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
    rwa [show 2 * n - n = n by omega] at eq
  have cv := congrArg (fun q : ℕ => q.factorization p) central
  rw [Nat.factorization_mul (mul_ne_zero hC hn) hn, Nat.factorization_mul hC hn,
    Finsupp.add_apply, Finsupp.add_apply] at cv
  have dv := congrArg (fun q : ℕ => q.factorization p) (Nat.factorial_mul_descFactorial h)
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) hD, Finsupp.add_apply] at dv
  simp only [legendre_eq_factorization _ _ hp] at less
  have v := prime_val_le_of_dvd hp hC div
  omega

def smallBlockers : Finset ℕ := {3,5,7,11,13,43,53,71}

theorem smallBlockers_prime : ∀ p ∈ smallBlockers, p.Prime := by
  decide +kernel

def blocked (w n : ℕ) : Prop :=
  n < w ∨ 2 * weight n < w + weight (n - w) ∨
    ∃ p ∈ smallBlockers, legendre p (2 * n) + legendre p (n - w) < 3 * legendre p n

instance (w n : ℕ) : Decidable (blocked w n) := by
  unfold blocked
  infer_instance

theorem blocked_impossible {w n : ℕ} (h : blocked w n) :
    ¬ n.descFactorial w ∣ n.centralBinom := by
  intro div
  have fit := full_divisibility_needs_width div
  rcases h with short | bad | ⟨p,hp,fail⟩
  · omega
  · have valid := (binary_test fit).mp (prime_val_le_of_dvd Nat.prime_two
      (Nat.centralBinom_ne_zero n) div)
    omega
  · exact legendre_failure (smallBlockers_prime p hp) fit fail div

#print axioms Erdos396FirstShell.legendre_eq_factorization
#print axioms Erdos396FirstShell.legendre_failure
#print axioms Erdos396FirstShell.blocked_impossible

end Erdos396FirstShell
