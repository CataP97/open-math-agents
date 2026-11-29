import FormalConjectures.ErdosProblems.«142»
import Mathlib.Tactic

/-! The adjacent omission case in rigidity at the finite packing bound. -/

namespace Erdos142ResiduePacking

private theorem index_eq {k a d i j : ℕ} (cop : d.Coprime k) (ik : i < k) (jk : j < k)
    (same : a+i*d ≡ a+j*d [MOD k]) : i = j := by
  have ordered {i j : ℕ} (le : i ≤ j) (bound : j < k)
      (h : a+i*d ≡ a+j*d [MOD k]) : i = j := by
    have term_le := Nat.add_le_add_left (Nat.mul_le_mul_right d le) a
    have div := (Nat.modEq_iff_dvd' term_le).mp h
    rw [Nat.add_sub_add_left, ← Nat.sub_mul] at div
    have diff := cop.symm.dvd_mul_right.mp div
    have zero := Nat.eq_zero_of_dvd_of_lt diff (by omega : j-i < k)
    omega
  rcases le_total i j with ij | ji
  · exact ordered ij jk same
  · exact (ordered ji ik same.symm).symm

/-- For every odd k at least five, a step k-2 progression avoids the adjacent-switch omissions. -/
theorem switch_progression {u s : ℕ} (spos : 0 < s) (smax : s ≤ 2*u+3) :
    let k := 2*u+5
    let d := 2*u+3
    ∃ a : ℕ, 1 ≤ a ∧ a+(k-1)*d ≤ k*(k-1) ∧
      ∀ i < k, ¬ (((a+i*d)%k = 0 ∧ a+i*d ≤ s*k) ∨
                  ((a+i*d)%k = 1 ∧ s*k < a+i*d)) := by
  dsimp only
  let k := 2*u+5
  let d := 2*u+3
  let t := u+2
  let N := k*(k-1)
  have kp : 0 < k := by dsimp [k]; omega
  have k1 : 1 < k := by dsimp [k]; omega
  have kk : k-1 = 2*u+4 := rfl
  have ko : Odd k := Nat.odd_iff.mpr (by dsimp [k]; omega)
  have kd : d = k-2 := rfl
  have cop : d.Coprime k := by
    rw [kd]
    exact (Nat.coprime_self_sub_left (by omega : 2 ≤ k)).mpr
      (Nat.prime_two.coprime_iff_not_dvd.mpr ko.not_two_dvd_nat)
  change ∃ a : ℕ, 1 ≤ a ∧ a+(k-1)*d ≤ N ∧
    ∀ i < k, ¬ (((a+i*d)%k = 0 ∧ a+i*d ≤ s*k) ∨
                ((a+i*d)%k = 1 ∧ s*k < a+i*d))
  have enough {a j₀ j₁ : ℕ} (a1 : 1 ≤ a) (inside : a+(k-1)*d ≤ N)
      (j0 : j₀<k) (j1 : j₁<k)
      (r0 : (a+j₀*d)%k=0) (r1 : (a+j₁*d)%k=1)
      (after : s*k < a+j₀*d) (before : a+j₁*d ≤ s*k) :
      ∃ a : ℕ, 1 ≤ a ∧ a+(k-1)*d ≤ N ∧
        ∀ i < k, ¬ (((a+i*d)%k = 0 ∧ a+i*d ≤ s*k) ∨
                    ((a+i*d)%k = 1 ∧ s*k < a+i*d)) := by
    refine ⟨a,a1,inside,?_⟩
    intro i ik hit
    rcases hit with ⟨residue, left⟩ | ⟨residue, right⟩
    · have eq := index_eq (a := a) cop ik j0 (residue.trans r0.symm)
      rw [eq] at left
      exact (not_lt_of_ge left) after
    · have eq := index_eq (a := a) cop ik j1 (residue.trans r1.symm)
      rw [eq] at right
      exact (not_lt_of_ge before) right
  by_cases low : s < t
  · have term0 : 1 + (u+3)*d = t*k := by dsimp [d,t,k]; ring
    have limit : 1+(k-1)*d ≤ N := by dsimp [N]; rw [kk]; dsimp [d,k]; nlinarith
    have after := Nat.mul_lt_mul_of_pos_right low kp
    rw [← term0] at after
    refine enough (a := 1) (j₀ := u+3) (j₁ := 0) (by decide) limit
      (by dsimp [k]; omega) (by omega) ?_ ?_ after ?_
    · rw [term0, Nat.mul_mod_left]
    · simpa using Nat.mod_eq_of_lt k1
    · simpa only [zero_mul, add_zero] using (show 1 ≤ s*k from Nat.mul_pos spos kp)
  · by_cases middle : s = t
    · have term0 : k+1+(u+3)*d = (t+1)*k := by dsimp [d,t,k]; ring
      have limit : k+1+(k-1)*d ≤ N := by dsimp [N]; rw [kk]; dsimp [d,k]; nlinarith
      refine enough (a := k+1) (j₀ := u+3) (j₁ := 0) (by omega) limit
        (by dsimp [k]; omega) (by omega) ?_ ?_ ?_ ?_
      · rw [term0, Nat.mul_mod_left]
      · simp [Nat.mod_eq_of_lt k1]
      · rw [term0,middle]
        exact Nat.mul_lt_mul_of_pos_right (by omega) kp
      · rw [middle]
        simp only [zero_mul, add_zero]
        have lower := Nat.mul_le_mul_right k (show 2 ≤ t by dsimp [t]; omega)
        omega
    · have tlt : t < s := by omega
      have term0 : 2*(k-1)+(k-1)*d = N := by dsimp [N]; rw [kk]; dsimp [d,k]; ring
      have term1 : 2*(k-1)+(u+1)*d = t*k+1 := by rw [kk]; dsimp [d,t,k]; ring
      refine enough (a := 2*(k-1)) (j₀ := k-1) (j₁ := u+1)
        (by omega) term0.le (by omega) (by dsimp [k]; omega) ?_ ?_ ?_ ?_
      · rw [term0]
        simp [N]
      · rw [term1, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt k1]
      · rw [term0]
        have sk : s < k-1 := by rw [kk]; omega
        exact (Nat.mul_lt_mul_of_pos_right sk kp).trans_eq (by simp [N,mul_comm])
      · rw [term1]
        have lt := Nat.mul_lt_mul_of_pos_right tlt kp
        omega

end Erdos142ResiduePacking

#print axioms Erdos142ResiduePacking.switch_progression
