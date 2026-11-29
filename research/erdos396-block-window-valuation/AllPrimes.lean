import WindowDemand

/-! The compressed comparisons recover the original divisibility test for a full window. -/

namespace Erdos396Window

open Nat

private theorem dvd_iff_all_prime_parts {a b : ℕ} (ha : a≠0) (hb : b≠0) :
    a ∣ b ↔ ∀ p : ℕ, p.Prime → p^(padicValNat p a) ∣ b := by
  constructor
  · intro h p hp
    let : Fact p.Prime := ⟨hp⟩
    rw [padicValNat_dvd_iff_le hb, ←Nat.factorization_def _ hp, ←Nat.factorization_def _ hp]
    exact ((Nat.factorization_le_iff_dvd ha hb).mpr h) p
  · intro h
    apply (Nat.factorization_le_iff_dvd ha hb).mp
    intro p
    by_cases hp : p.Prime
    · let : Fact p.Prime := ⟨hp⟩
      have bound := h p hp
      rwa [padicValNat_dvd_iff_le hb, ←Nat.factorization_def _ hp, ←Nat.factorization_def _ hp] at bound
    · rw [Nat.factorization_eq_zero_of_not_prime a hp]
      exact Nat.zero_le _

/-- Each prime may use its own block exponent. The resulting inequalities are
equivalent to divisibility of the complete descending factorial. -/
theorem full_window_test {n w : ℕ} (hw : w ≤ n) (exponent : ℕ→ℕ) :
    n.descFactorial w ∣ n.centralBinom ↔
      ∀ p : ℕ, p.Prime →
        let P := p^(exponent p)
        let u := n/P
        let r := n%P
        let v := (n-w)/P
        let s := (n-w)%P
        (u-v)*padicValNat p P.factorial + padicValNat p (u.descFactorial (u-v)) +
          padicValNat p r.factorial ≤ padicValNat p s.factorial +
          padicValNat p u.centralBinom + padicValNat p r.centralBinom +
          (if P ≤ 2*r then padicValNat p (2*u+1) else 0) := by
  rw [dvd_iff_all_prime_parts ((Nat.descFactorial_pos.mpr hw).ne') (Nat.centralBinom_ne_zero _)]
  have h (p : ℕ) (hp : p.Prime) :=
    compressed_window_test (p:=p) (e:=exponent p) hp hw
      (Nat.mod_lt n (pow_pos hp.pos _)) (Nat.mod_lt (n-w) (pow_pos hp.pos _))
      (Nat.div_add_mod n (p^(exponent p))).symm (Nat.div_add_mod (n-w) (p^(exponent p))).symm
  exact ⟨fun assume p hp => (h p hp).mp (assume p hp),
    fun assume p hp => (h p hp).mpr (assume p hp)⟩

end Erdos396Window

#print axioms Erdos396Window.full_window_test
