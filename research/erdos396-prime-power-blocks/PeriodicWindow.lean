import ShiftValuations

/-! The local residue conditions suffice throughout their arithmetic progressions. -/

namespace Erdos396ReflectedCarries

open Finset

theorem periodic_window_prime_test {p e s q i w n : ℕ} (hp : p.Prime) (he : 0 < e) (hs : 0 < s)
    (hi : i < w) (hw : w < p) (hOffset : 2*i < p)
    (hq : q ∈ sufficientCofactors p s e)
    (hMod : n%p^(e+s) = p^e*q+i) :
    padicValNat p (n.descFactorial w) = e ∧ e ≤ padicValNat p n.centralBinom := by
  obtain ⟨hUnitMem,hEnough⟩ := mem_filter.mp hq
  have hUnit : ¬p ∣ q := (mem_filter.mp hUnitMem).2
  let T := n/p^(e+s)
  let Q := p^s*T+q
  have hDivision : (p^e*q+i)+p^(e+s)*T = n := by
    rw [← hMod]
    exact Nat.mod_add_div _ _
  have hWrite : p^e*Q+i=n := by
    calc
      _ = (p^e*q+i)+p^(e+s)*T := by dsimp only [Q]; rw [pow_add]; ring
      _ = _ := hDivision
  have hPower : p ∣ p^s := by
    simpa only [pow_one] using (pow_dvd_pow p (show 1 ≤ s by omega))
  have hNewUnit : ¬p ∣ Q := by
    intro hDvd
    have hSub := Nat.dvd_sub hDvd (hPower.mul_right T)
    exact hUnit ((show Q-p^s*T=q by dsimp [Q]; omega) ▸ hSub)
  refine ⟨?_,?_⟩
  · rw [← hWrite]
    exact window_valuation_unique_offset hp he hi hw hNewUnit
  · have hSmall : p^e*q+i < p^(e+s) := by
      rw [← hMod]
      exact Nat.mod_lt n (pow_pos hp.pos _)
    have hBlock := Erdos396PrimePowerBlocks.central_binomial_block hp (e+s) T (p^e*q+i) hSmall
    have hRev : p^(e+s)*T+(p^e*q+i)=n := (Nat.add_comm _ _).trans hDivision
    rw [hRev] at hBlock
    have hLocal : e ≤ (p^e*q+i).centralBinom.factorization p := by
      rw [Erdos396PrimePowerBlocks.central_binomial_small_offset hp he hOffset,
        Nat.factorization_def _ hp]
      exact hEnough
    rw [← Nat.factorization_def _ hp]
    omega

#print axioms periodic_window_prime_test

end Erdos396ReflectedCarries
