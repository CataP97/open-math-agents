import WeightedSupply
import Mathlib.Data.Nat.Factorization.Basic

/-! A geometric error bound for the fixed-prime window failure count. -/

namespace Erdos396UnitStepCorrelations

open Finset

private theorem bernoulli_nat (x j : ℕ) :
    x^(j+1)+(j+1)*x^j ≤ (x+1)^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hExpand :
        (x+1)*(x^(j+1)+(j+1)*x^j) =
          x^(j+2)+(j+2)*x^(j+1)+(j+1)*x^j := by
      simp only [pow_succ (a := x) (n := j+1), pow_succ (a := x) (n := j)]
      ring
    calc
      _ ≤ (x+1)*(x^(j+1)+(j+1)*x^j) := by rw [hExpand]; exact Nat.le_add_right _ _
      _ ≤ (x+1)*(x+1)^(j+1) := Nat.mul_le_mul_left _ ih
      _ = _ := (pow_succ' _ _).symm

private theorem two_mul_pow_le_succ_pow {x : ℕ} (hx : 0 < x) : 2*x^x ≤ (x+1)^x := by
  cases x with
  | zero => omega
  | succ j =>
    have h := bernoulli_nat (j+1) j
    have hSplit : (j+1)*(j+1)^j = (j+1)^(j+1) := (pow_succ' _ _).symm
    rw [hSplit] at h
    omega

private theorem large_demand_bound {p : ℕ} (hp : p.Prime) {a b w : ℕ}
    (ha : a ≤ b) (hw : w ≤ p^a) :
    ((range (p^b)).filter fun n => w ≤ n ∧ w*a < (n.descFactorial w).factorization p).card
      ≤ p^(b-a)*w := by
  have hTarget : (range (p^(b-a)) ×ˢ range w).card = p^(b-a)*w := by simp
  rw [← hTarget]
  apply card_le_card_of_injOn (fun n : ℕ => (n/(p^a), n%(p^a)))
  · intro n hn
    obtain ⟨hnB, hnW, hDemand⟩ := mem_filter.mp hn
    have hPB : p^(b-a)*p^a = p^b := by rw [← pow_add, Nat.sub_add_cancel ha]
    have hnQ : n/(p^a) < p^(b-a) :=
      (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr (hPB.symm ▸ mem_range.mp hnB)
    have hDemand' : w*a < ∑ i ∈ range w, (n-i).factorization p := by
      rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply (fun i hi =>
        (Nat.sub_pos_of_lt ((mem_range.mp hi).trans_le hnW)).ne')] at hDemand
      exact hDemand
    have hSome : ∃ i ∈ range w, a < (n-i).factorization p := by
      by_contra! hNone
      have hSum : (∑ i ∈ range w, (n-i).factorization p) ≤ ∑ _i ∈ range w, a :=
        sum_le_sum hNone
      simp at hSum
      omega
    obtain ⟨i, hi, hVi⟩ := hSome
    have hilt := (mem_range.mp hi).trans_le hnW
    have hDiv := (hp.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt hilt).ne').mpr hVi.le
    have hMod : i % p^a = n % p^a := Nat.modEq_of_dvd' hilt.le hDiv
    rw [Nat.mod_eq_of_lt ((mem_range.mp hi).trans_le hw)] at hMod
    refine mem_product.mpr ⟨mem_range.mpr hnQ, ?_⟩
    change n % p^a ∈ range w
    rwa [← hMod]
  · intro n _ m _ h
    rw [← Nat.div_add_mod n (p^a), ← Nat.div_add_mod m (p^a), (Prod.mk.inj h).1, (Prod.mk.inj h).2]

/-- At N = p^((2p-1)(w+1)a), the count of p-adic failures is bounded by
(w+1) N / 2^a. The displayed form needs no division or rounding. -/
theorem prime_failure_power_bound {p : ℕ} (hp : p.Prime) (w a : ℕ) (hw : w ≤ p^a) :
    let N := p^((2*p-1)*(w+1)*a)
    2^a*((range N).filter fun n => w ≤ n ∧
      n.centralBinom.factorization p < (n.descFactorial w).factorization p).card ≤ (w+1)*N := by
  dsimp only
  let b := (2*p-1)*(w+1)*a
  let k := w*a
  let l := (w+1)*a
  let N := p^b
  let S := (range N).filter (fun n => n.centralBinom.factorization p < k)
  let D := (range N).filter (fun n => w ≤ n ∧ k < (n.descFactorial w).factorization p)
  let F := (range N).filter (fun n => w ≤ n ∧
    n.centralBinom.factorization p < (n.descFactorial w).factorization p)
  change 2^a*F.card ≤ (w+1)*N
  have hBase : 0 < 2*p-1 := by have := hp.two_le; omega
  have hBlock : b = (2*p-1)*l := by simp only [b, l, Nat.mul_assoc]
  have hSum : l = k+a := by dsimp [k, l]; ring
  have hbL : l ≤ b := by
    rw [hBlock]
    exact Nat.le_mul_of_pos_left _ hBase
  have hkb : k ≤ b := by omega
  have hab : a ≤ b := by omega
  have hBasePow : 2*(2*p-1)^(2*p-1) ≤ (2*p)^(2*p-1) := by
    have h := two_mul_pow_le_succ_pow hBase
    rwa [show 2*p-1+1=2*p by omega] at h
  have hPowers : 2^l*(2*p-1)^b ≤ (2*p)^b := by
    have h := Nat.pow_le_pow_left hBasePow l
    simpa only [Nat.mul_pow, ← pow_mul, ← hBlock] using h
  have hSScaled : 2^b*(2^a*S.card) ≤ 2^b*N := calc
    _ = 2^l*(2^(b-k)*S.card) := by
      rw [← Nat.mul_assoc, ← pow_add, ← Nat.mul_assoc, ← pow_add,
        show b+a = l+(b-k) by omega]
    _ ≤ 2^l*(2*p-1)^b := Nat.mul_le_mul_left _ (weighted_supply_bound hp b k)
    _ ≤ (2*p)^b := hPowers
    _ = _ := Nat.mul_pow _ _ _
  have hS : 2^a*S.card ≤ N := Nat.le_of_mul_le_mul_left hSScaled (by positivity)
  have hD : 2^a*D.card ≤ w*N := calc
    _ ≤ p^a*(p^(b-a)*w) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hp.two_le _) (large_demand_bound hp hab hw)
    _ = _ := by
      dsimp only [N]
      rw [← Nat.mul_assoc, ← pow_add, show a+(b-a)=b by omega, Nat.mul_comm]
  have hUnion : F ⊆ S ∪ D := by
    intro n hn
    obtain ⟨hnR, hnW, hBad⟩ := mem_filter.mp hn
    by_cases h : k < (n.descFactorial w).factorization p
    · exact mem_union_right _ (mem_filter.mpr ⟨hnR, hnW, h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hnR, by omega⟩)
  calc
    _ ≤ 2^a*(S.card+D.card) := Nat.mul_le_mul_left _
      ((card_le_card hUnion).trans (card_union_le _ _))
    _ = 2^a*S.card+2^a*D.card := Nat.mul_add _ _ _
    _ ≤ N+w*N := Nat.add_le_add hS hD
    _ = _ := by ring

#print axioms prime_failure_power_bound

end Erdos396UnitStepCorrelations
