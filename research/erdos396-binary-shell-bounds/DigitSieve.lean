import LegendreObstruction

/-! A factorial-deficit test using only the base-p digit sums. -/

namespace Erdos396FirstShell

def pWeight (p n : ℕ) : ℕ := (Nat.digits p n).sum

theorem digit_failure {p n w : ℕ} (hp : p.Prime) (fit : w ≤ n)
    (deficit : 3 * pWeight p n < w + pWeight p (2*n) + pWeight p (n-w)) :
    ¬ n.descFactorial w ∣ n.centralBinom := by
  intro h
  have ok : 3 * legendre p n ≤ legendre p (2*n) + legendre p (n-w) :=
    le_of_not_gt (fun bad => legendre_failure hp fit bad h)
  have digits (m : ℕ) : (p - 1) * legendre p m = m - pWeight p m := by
    rw [legendre_eq_factorization p m hp]
    exact Nat.sub_one_mul_factorization_factorial hp
  have scale := Nat.mul_le_mul_left (p - 1) ok
  rw [show (p-1)*(3*legendre p n) = 3*((p-1)*legendre p n) by ring,
    Nat.mul_add, digits, digits, digits] at scale
  have bound (m : ℕ) : pWeight p m ≤ m := Nat.digit_sum_le p m
  have hn := bound n
  have hd := bound (2*n)
  have hw := bound (n-w)
  omega

def blockedDigits (w n : ℕ) : Prop :=
  n < w ∨ 2 * weight n < w + weight (n-w) ∨
    ∃ p ∈ smallBlockers, 3 * pWeight p n < w + pWeight p (2*n) + pWeight p (n-w)

instance (w n : ℕ) : Decidable (blockedDigits w n) := by
  unfold blockedDigits
  infer_instance

theorem blocked_digits_impossible {w n : ℕ} (h : blockedDigits w n) :
    ¬ n.descFactorial w ∣ n.centralBinom := by
  intro div
  have fit := full_divisibility_needs_width div
  rcases h with short | bad | ⟨p,hp,fail⟩
  · omega
  · exact blocked_impossible (Or.inr (Or.inl bad)) div
  · exact digit_failure (smallBlockers_prime p hp) fit fail div

#print axioms Erdos396FirstShell.digit_failure
#print axioms Erdos396FirstShell.blocked_digits_impossible

end Erdos396FirstShell
