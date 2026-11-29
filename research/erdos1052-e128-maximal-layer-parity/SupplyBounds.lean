import TernaryParity

/-! The arithmetic consequences of the odd binary valuations and the unitary balance. -/

namespace Erdos1052LayerParity

open Finset

theorem upper_layer_prime_size {q : ℕ} (hq : 2 ≤ q) (hq3 : q%3=2)
    (hd : 64*65537^119 ∣ q-1) : 10^575 ≤ q := by
  have twice {M q : ℕ} (hM : M%3=2) (hq : 2≤q) (hr : q%3=2)
      (hdiv : M ∣ q-1) : 2*M+1≤q := by
    obtain ⟨m, hm⟩ := hdiv
    have heq := (Nat.sub_eq_iff_eq_add (show 1≤q by omega)).mp hm
    rw [heq, Nat.add_mod, Nat.mul_mod M, hM] at hr
    have hmin : 2 ≤ m := by omega
    rw [heq, Nat.mul_comm 2]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hmin) 1
  exact (show 10^575 ≤ 2*(64*65537^119)+1 by decide +kernel).trans
    (twice (by decide +kernel) hq hq3 hd)

theorem outside_supply_bounds {S T : Finset ℕ} {binary total outside : ℕ → ℕ}
    (hset : S = insert 65537 (insert 14379237889 T)) (hcount : T.card=119)
    (hF : 65537∉T) (hQ : 14379237889∉T)
    (hbal : ∀ q∈S, total q = binary q + outside q)
    (hEven : ∀ q∈T, Even (total q)) (hOdd : ∀ q∈T, Odd (binary q))
    (hFb : binary 65537=120) (hFt : 128≤total 65537) (hQb : binary 14379237889=0) :
    (∀ q∈T, Odd (outside q)) ∧ 127 + total 14379237889 ≤ ∑ q∈S, outside q := by
  classical
  have ht : T ⊆ S := by
    rw [hset]
    intro q hq
    exact mem_insert_of_mem (mem_insert_of_mem hq)
  have hFQ : 65537∉insert 14379237889 T := by simp [hF]
  have hbF := hbal 65537 (by rw [hset]; exact mem_insert_self _ _)
  have hbQ := hbal 14379237889 (by rw [hset]; exact mem_insert_of_mem (mem_insert_self _ _))
  rw [hFb] at hbF
  rw [hQb, zero_add] at hbQ
  have hf : 8 ≤ outside 65537 := by omega
  have parity (q : ℕ) (hq : q∈T) : Odd (outside q) :=
    odd_outside_supply (hEven q hq) (hOdd q hq) (hbal q (ht hq))
  have hsum : 119 ≤ ∑ q∈T, outside q := by
    calc
      _ = T.card := hcount.symm
      _ = ∑ _q∈T, (1:ℕ) := by simp
      _ ≤ _ := sum_le_sum (fun q hq => by
        have h := Nat.odd_iff.mp (parity q hq)
        omega)
  refine ⟨parity, ?_⟩
  rw [hset, sum_insert hFQ, sum_insert hQ, ← hbQ]
  omega

#print axioms upper_layer_prime_size
#print axioms outside_supply_bounds

end Erdos1052LayerParity
