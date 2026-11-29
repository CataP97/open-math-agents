import WindowMargin
import IndexSelection
import Saturation

/-! Cofinal windows with the registered small-prime condition and a uniform tail size margin. -/

namespace Erdos396CyclotomicPowers

open Finset

private theorem valuation_sum_of_saturation {w n p : ℕ}
    (hn : w≤n) (hp : p.Prime) (hd : p^(w+1) ∣ n+1) :
    ∑ i∈range w, padicValNat p (n-i) ≤ w+1 := by
  let : Fact p.Prime := ⟨hp⟩
  have eq (i : ℕ) (hi : i ∈ range w) :
      (n-i).factorization p = (i+1).factorization p := by
    have hiw := mem_range.mp hi
    have hrow : n+1-(i+1) = n-i := by omega
    have hlow : (i+1).factorization p < w+1 := by
      rw [Nat.factorization_def _ hp]
      exact (Nat.padicValNat_le_self (p:=p) (i+1)).trans_lt (by omega)
    rw [← hrow]
    exact Erdos396Saturation.factorization_sub_of_saturation hp (by omega) (by omega) hd hlow
  have hfact : (w.factorial).factorization p = ∑ i∈range w, (i+1).factorization p := by
    rw [Nat.factorial_eq_prod_range_add_one,
      Nat.factorization_prod_apply (fun _ _ => Nat.succ_ne_zero _)]
  calc
    _ = ∑ i∈range w, (n-i).factorization p := by simp only [Nat.factorization_def _ hp]
    _ = ∑ i∈range w, (i+1).factorization p := sum_congr rfl eq
    _ = padicValNat p w.factorial := by rw [← hfact, Nat.factorization_def _ hp]
    _ ≤ w+1 := (padicValNat_factorial_le p w).trans (Nat.le_succ _)

theorem cofinal_windows_with_prime_power_margin (K r Bmin Nmin : ℕ) :
    ∃ k, K≤k ∧ ∃ B n, 2*k≤B ∧ Bmin≤B ∧ k<n ∧ Nmin<n ∧ ∃ L : ℕ → ℕ,
      (∀ p : ℕ, p.Prime → p≤B →
        p^L p∣n+1 ∧ ∑ i∈range (k+1), padicValNat p (n-i) ≤ L p) ∧
      (∀ p : ℕ, p.Prime → B<p → ∀ i≤k, p∣n-i →
        (p^padicValNat p (n-i))^r ≤ n-i) := by
  classical
  let w := K+1
  obtain ⟨e,he,hcop,hroom⟩ := compatible_indices w r
  let total := ∑ i : Fin w, e i
  let B := Bmin+2*w+total
  let P := (range (B+1)).filter Nat.Prime
  have hprime {p : ℕ} (hp : p∈P) : p.Prime := (mem_filter.mp hp).2
  have hmem {p : ℕ} (hp : p.Prime) (hle : p≤B) : p∈P :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), hp⟩
  have hProw (i : Fin w) : (i.val+1).primeFactors ⊆ P := by
    intro p hp
    have hle := Nat.le_of_dvd (Nat.zero_lt_succ i.val) (Nat.dvd_of_mem_primeFactors hp)
    have hi := i.isLt
    exact hmem (Nat.prime_of_mem_primeFactors hp) (by dsimp [B]; omega)
  have hPindex (i : Fin w) : (e i).primeFactors ⊆ P := by
    intro p hp
    have hle := Nat.le_of_dvd (he i) (Nat.dvd_of_mem_primeFactors hp)
    have htotal : e i≤total := single_le_sum (f:=e) (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact hmem (Nat.prime_of_mem_primeFactors hp) (by dsimp [B]; omega)
  obtain ⟨A,E,M,hA,hE,run⟩ :=
    eventual_window_margin (L:=w+1) (fun _ hp => hprime hp) hProw e he hcop hPindex hroom
  let t := max M (Nmin+2)
  let n := A*t^E-1
  have ht : M≤t := le_max_left _ _
  obtain ⟨hw,hsat,hmargin⟩ := run t ht
  have hsize : t≤A*t^E := by
    have hN : Nmin+2≤t := le_max_right _ _
    calc
      t = t^1 := (pow_one t).symm
      _ ≤ t^E := Nat.pow_le_pow_right (by omega) hE
      _ ≤ A*t^E := Nat.le_mul_of_pos_left _ hA
  have hKn : K<n := hw
  have hn : Nmin<n := by
    have hT : Nmin+2≤t := le_max_right _ _
    dsimp [n]
    omega
  refine ⟨K,le_rfl,B,n,by dsimp [B,w]; omega,by dsimp [B]; omega,
    hKn,hn,fun _ => w+1,?_,?_⟩
  · intro p hp hpB
    have hd := hsat p (hmem hp hpB)
    exact ⟨hd,valuation_sum_of_saturation hw hp hd⟩
  · intro p hp hpB i hi hd
    have hnP : p∉P := fun h => (not_lt_of_ge (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1))) hpB
    let j : Fin w := ⟨i, Nat.lt_succ_of_le hi⟩
    simpa only [Nat.factorization_def _ hp] using hmargin j p hp hnP hd

#print axioms cofinal_windows_with_prime_power_margin

end Erdos396CyclotomicPowers
