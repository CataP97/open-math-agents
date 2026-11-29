import DegreeMargin
import WindowCRT

/-! Simultaneous control of the entire prime power in every large-prime row. -/

namespace Erdos396CyclotomicPowers

open Finset

theorem eventual_window_margin {w L r : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime)
    (hcover : ∀ i : Fin w, (i.val+1).primeFactors ⊆ P)
    (e : Fin w → ℕ) (he : ∀ i, 0 < e i)
    (hcop : Pairwise (Function.onFun Nat.Coprime e))
    (hindex : ∀ i, (e i).primeFactors ⊆ P)
    (hroom : ∀ i, r * (e i).totient < e i) :
    ∃ A E M : ℕ, 0 < A ∧ 0 < E ∧
      ∀ t≥M, let n := A*t^E-1
        w ≤ n ∧ (∀ p∈P, p^L∣n+1) ∧
        ∀ (i : Fin w) (p : ℕ), p.Prime → p∉P → p∣n-i.val →
          (p^((n-i.val).factorization p))^r ≤ n-i.val := by
  classical
  obtain ⟨A, E, hA, hE, heD, hL, base, hb, hfamily⟩ :=
    simultaneous_power_window (L:=L) hP hcover e he hcop
  let cutoff (i : Fin w) := (eventual_prime_power_margin (he i) (hroom i)).choose
  have hcutoff (i : Fin w) := (eventual_prime_power_margin (he i) (hroom i)).choose_spec
  let M := w+2 + ∑ i, cutoff i
  refine ⟨A,E,M,hA,hE,?_⟩
  intro t ht
  dsimp only
  let N := A*t^E
  have ht2 : 2 ≤ t := by dsimp [M] at ht; omega
  have hwt : w+2 ≤ t := by dsimp [M] at ht; omega
  have t_le_mul_pow {a b : ℕ} (ha : 0<a) (hb : 0<b) : t ≤ a*t^b := by
    calc
      t = t^1 := (pow_one t).symm
      _ ≤ t^b := Nat.pow_le_pow_right (by omega) hb
      _ ≤ a*t^b := Nat.le_mul_of_pos_left _ ha
  have htN : t ≤ N := t_le_mul_pow hA hE
  have hnadd : N-1+1=N := Nat.sub_add_cancel (by omega)
  refine ⟨by change w ≤ N-1; omega, ?_, ?_⟩
  · intro p hp
    change p^L ∣ N-1+1
    rw [hnadd]
    exact (hL p hp).trans (dvd_mul_right A _)
  · intro i p hp hnot hd
    let x := base i*t^(E/e i)
    have hquot : 0 < E/e i := Nat.div_pos (Nat.le_of_dvd hE (heD i)) (he i)
    have htx : t ≤ x := t_le_mul_pow (hb i) hquot
    have hX : 1 < x := by omega
    have hcut : cutoff i ≤ x := by
      have hi : cutoff i ≤ ∑ j, cutoff j :=
        single_le_sum (f := cutoff) (fun _ _ => Nat.zero_le _) (mem_univ i)
      have hMt : (∑ j, cutoff j) ≤ t := by dsimp [M] at ht; omega
      exact hi.trans (hMt.trans htx)
    have hNoI : ¬ p∣i.val+1 := fun hh =>
      hnot (hcover i (Nat.mem_primeFactors.mpr ⟨hp,hh,by omega⟩))
    have hNoE : ¬p∣e i := fun hh =>
      hnot (hindex i (Nat.mem_primeFactors.mpr ⟨hp,hh,(he i).ne'⟩))
    have hrow : N-1-i.val = (i.val+1)*(x^e i-1) := by
      have hf : N = (i.val+1)*x^e i := hfamily t i
      rw [hf, Nat.mul_sub, mul_one]
      omega
    change p∣N-1-i.val at hd
    change (p^((N-1-i.val).factorization p))^r ≤ N-1-i.val
    rw [hrow] at hd ⊢
    have hpX : p∣x^e i-1 := (hp.dvd_mul.mp hd).resolve_left hNoI
    have hX0 : x^e i-1 ≠ 0 :=
      Nat.sub_ne_zero_of_lt ((Nat.one_lt_pow_iff (he i).ne').mpr hX)
    rw [Nat.factorization_mul (by omega) hX0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hNoI, zero_add]
    exact (hcutoff i x hcut p hp hNoE hpX).trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))

#print axioms eventual_window_margin

end Erdos396CyclotomicPowers
