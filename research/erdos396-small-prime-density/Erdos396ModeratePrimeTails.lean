import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A quantitative bound for moderate-prime valuation failures in Erdős 396. -/

namespace Erdos396ModeratePrimeTails

open Finset

def digit (n p j : ℕ) : ℕ := n / p ^ j % p

private theorem high_digit_carries {n p j : ℕ} (h : p ≤ digit n p j + digit n p j) :
    p ^ (j + 1) ≤ n % p ^ (j + 1) + n % p ^ (j + 1) := by
  have hdiv : n % p ^ (j + 1) / p ^ j = digit n p j := by
    simp only [digit, pow_succ, Nat.mod_mul_right_div_self]
  have hlo := Nat.div_mul_le_self (n % p ^ (j + 1)) (p ^ j)
  rw [hdiv] at hlo
  calc
    p ^ (j + 1) = p * p ^ j := pow_succ' _ _
    _ ≤ (digit n p j + digit n p j) * p ^ j := Nat.mul_le_mul_right _ h
    _ = digit n p j * p ^ j + digit n p j * p ^ j := add_mul _ _ _
    _ ≤ _ := Nat.add_le_add hlo hlo

theorem one_supply_of_high_digit {n p j : ℕ} (hp : p.Prime)
    (h : (p + 1) / 2 ≤ digit n p j) : 0 < n.centralBinom.factorization p := by
  let M := j + n + n + 2
  have hlog : Nat.log p (n+n) < M :=
    (Nat.log_le_self p (n+n)).trans_lt (by dsimp [M]; omega)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  apply card_pos.mpr
  exact ⟨j+1, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by dsimp [M]; omega⟩,
    high_digit_carries (by omega)⟩⟩

def lowDigits (p h : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => (range h ×ˢ lowDigits p h k).image fun x => p*x.2+x.1

theorem card_lowDigits_le (p h k : ℕ) : (lowDigits p h k).card ≤ h^k := by
  induction k with
  | zero => simp [lowDigits]
  | succ k ih =>
    rw [lowDigits, pow_succ']
    exact card_image_le.trans (by
      rw [card_product, card_range]
      exact Nat.mul_le_mul_left _ ih)

theorem mem_lowDigits {p h k x : ℕ} (hp : 0 < p) (hx : x < p^k)
    (hD : ∀ j < k, digit x p j < h) : x ∈ lowDigits p h k := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    simp [lowDigits, show x = 0 by omega]
  | succ k ih =>
    have hq : x/p < p^k := (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [← pow_succ])
    have htail (j : ℕ) (hj : j < k) : digit (x/p) p j < h := by
      simpa only [digit, Nat.div_div_eq_div_mul, ← pow_succ'] using hD (j+1) (by omega)
    have hhead : x % p < h := by simpa [digit] using hD 0 (Nat.succ_pos k)
    rw [lowDigits]
    exact mem_image.mpr ⟨(x%p,x/p), mem_product.mpr ⟨mem_range.mpr hhead, ih hq htail⟩,
      Nat.div_add_mod x p⟩

theorem digit_mod_pow {p L n j : ℕ} (hj : j < L) :
    digit (n % p^L) p j = digit n p j := by
  unfold digit
  rw [← Nat.sub_add_cancel hj.le, pow_add, Nat.mod_mul_left_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))

theorem card_periodic_le (R : Finset ℕ) (M N : ℕ) :
    ((range N).filter fun n => n % M ∈ R).card ≤ (N/M+1)*R.card := by
  rw [← card_range (n := N/M+1), ← card_product]
  apply card_le_card_of_injOn (fun n : ℕ => (n/M,n%M))
  · intro n hn
    obtain ⟨hn, hR⟩ := mem_filter.mp hn
    have hq := Nat.div_le_div_right (c := M) (Nat.le_of_lt (mem_range.mp hn))
    exact mem_product.mpr ⟨mem_range.mpr (by
      change n/M < N/M+1
      omega), hR⟩
  · intro n _ m _ h
    rw [← Nat.div_add_mod n M, ← Nat.div_add_mod m M, Prod.mk.inj h |>.1, Prod.mk.inj h |>.2]

theorem prime_divides_offset {p n : ℕ} (hp : p.Prime) :
    ∀ w, p ∣ n.descFactorial w → ∃ i < w, p ∣ n-i := by
  intro w
  induction w with
  | zero => simp [hp.not_dvd_one]
  | succ w ih =>
    rw [Nat.descFactorial_succ]
    intro h
    rcases hp.dvd_mul.mp h with hLast | hFirst
    · exact ⟨w, by omega, hLast⟩
    · obtain ⟨i, hi, hD⟩ := ih hFirst
      exact ⟨i, by omega, hD⟩

theorem offset_eq_remainder {p n i : ℕ} (hin : i ≤ n)
    (hip : i < p) (hD : p ∣ n-i) : n%p = i := by
  have h := Nat.modEq_of_dvd' hin hD
  change i%p = n%p at h
  rw [Nat.mod_eq_of_lt hip] at h
  exact h.symm

noncomputable def singleCopyFailures (N w p : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter fun n => w ≤ n ∧
    (n.descFactorial w).factorization p = 1 ∧ n.centralBinom.factorization p = 0

private def lowerResidues (p w L : ℕ) : Finset ℕ :=
  (range w ×ˢ lowDigits p ((p+1)/2) L).image fun x => p*x.2+x.1

private theorem card_lowerResidues (p w L : ℕ) :
    (lowerResidues p w L).card ≤ w*((p+1)/2)^L := by
  apply card_image_le.trans
  rw [card_product, card_range]
  exact Nat.mul_le_mul_left _ (card_lowDigits_le _ _ _)

private theorem single_failure_residue {p n w L : ℕ} (hp : p.Prime) (hw : w ≤ p) (hwn : w ≤ n)
    (hD : (n.descFactorial w).factorization p = 1) (hS : n.centralBinom.factorization p = 0) :
    n % p^(L+1) ∈ lowerResidues p w L := by
  obtain ⟨i, hi, hip⟩ := prime_divides_offset hp w
    (Nat.dvd_of_factorization_pos (by omega : 0 < (n.descFactorial w).factorization p).ne')
  have hiEq := offset_eq_remainder (hi.trans_le hwn).le (hi.trans_le hw) hip
  let x := n % p^(L+1)
  let y := x/p
  have hy : y = n/p % p^L := by
    dsimp [y,x]
    rw [pow_succ', Nat.mod_mul_right_div_self]
  have hyLt : y < p^L := by rw [hy]; exact Nat.mod_lt _ (pow_pos hp.pos _)
  have hxMod : x%p = n%p :=
    Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))
  have hLower (j : ℕ) (hj : j < L) : digit y p j < (p+1)/2 := by
    rw [hy, digit_mod_pow hj]
    have hNot : digit n p (j+1) < (p+1)/2 := by
      by_contra! hHigh
      have hCarry := one_supply_of_high_digit hp hHigh
      omega
    simpa only [digit, Nat.div_div_eq_div_mul, ← pow_succ'] using hNot
  refine mem_image.mpr ⟨(x%p,y), mem_product.mpr ⟨?_, mem_lowDigits hp.pos hyLt hLower⟩,
    Nat.div_add_mod x p⟩
  rw [mem_range, hxMod, hiEq]
  exact hi

theorem single_copy_period_bound {p N w L : ℕ} (hp : p.Prime) (hw : w ≤ p)
    (hP : p^(L+1) ≤ N) :
    (singleCopyFailures N w p).card * p^(L+1) ≤ 2*N*w*((p+1)/2)^L := by
  classical
  let M := p^(L+1)
  let R := lowerResidues p w L
  let F := (range N).filter fun n => n%M ∈ R
  have hSub : singleCopyFailures N w p ⊆ F := by
    intro n hn
    obtain ⟨hnR, hnW, hnD, hnS⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hnR, single_failure_residue hp hw hnW hnD hnS⟩
  have hQuot := Nat.div_mul_le_self N M
  have hUpper : (N/M+1)*M ≤ 2*N := by
    rw [add_mul, one_mul]
    change M ≤ N at hP
    omega
  calc
    _ ≤ F.card * M := Nat.mul_le_mul_right _ (card_le_card hSub)
    _ ≤ ((N/M+1)*R.card)*M := Nat.mul_le_mul_right _ (card_periodic_le R M N)
    _ = ((N/M+1)*M)*R.card := by ring
    _ ≤ (2*N)*R.card := Nat.mul_le_mul_right _ hUpper
    _ ≤ (2*N)*(w*((p+1)/2)^L) := Nat.mul_le_mul_left _ (card_lowerResidues _ _ _)
    _ = _ := by ring

/-- Each pair of additional base-p digits halves the bound on single-copy failures. -/
theorem single_copy_geometric {p N w r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hw : w ≤ p)
    (hP : p^(2*r+1) ≤ N) :
    (singleCopyFailures N w p).card * p * 2^r ≤ 2*N*w := by
  let H := (p+1)/2
  have hH : 3*H ≤ 2*p := by dsimp [H]; omega
  have hSq : 2*H^2 ≤ p^2 := by
    have hz := Nat.mul_le_mul hH hH
    nlinarith only [hz, Nat.zero_le (H^2)]
  have hPow : 2^r * H^(2*r) ≤ p^(2*r) := calc
    _ = (2*H^2)^r := by rw [mul_pow, pow_mul]
    _ ≤ (p^2)^r := Nat.pow_le_pow_left hSq _
    _ = _ := (pow_mul _ _ _).symm
  have hRaw := single_copy_period_bound hp hw hP
  refine Nat.le_of_mul_le_mul_left (c := p^(2*r)) ?_ (pow_pos hp.pos _)
  calc
    _ = 2^r * ((singleCopyFailures N w p).card * p^(2*r+1)) := by rw [pow_succ]; ring
    _ ≤ 2^r * (2*N*w*H^(2*r)) := Nat.mul_le_mul_left _ hRaw
    _ = (2^r*H^(2*r))*(2*N*w) := by ring
    _ ≤ p^(2*r)*(2*N*w) := Nat.mul_le_mul_right _ hPow

private theorem prime_dvd_center {m p : ℕ} (hp : p.Prime) (hm : m < p) (h2m : p ≤ m+m) :
    p ∣ m.centralBinom := by
  apply Nat.dvd_of_factorization_pos
  have hlog : Nat.log p (m+m) < m+m+2 :=
    (Nat.log_le_self p (m+m)).trans_lt (by omega)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  apply (card_pos.mpr ?_).ne'
  refine ⟨1, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩⟩
  simpa [Nat.mod_eq_of_lt hm] using h2m

private theorem product_distinct_primes_dvd (s : Finset ℕ) (m : ℕ)
    (hp : ∀ p ∈ s, p.Prime) (hd : ∀ p ∈ s, p ∣ m) :
    (∏ p ∈ s, p) ∣ m := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hNot ih =>
    rw [prod_insert hNot]
    have hPC := hp p (mem_insert_self _ _)
    have hC : p.Coprime (∏ q ∈ s, q) := Nat.coprime_prod_right_iff.mpr (fun q hq => by
      have hqP := hp q (mem_insert_of_mem hq)
      exact (Nat.coprime_primes hPC hqP).mpr (fun h => hNot (h.symm ▸ hq)))
    exact hC.mul_dvd_of_dvd_of_dvd (hd p (mem_insert_self _ _))
      (ih (fun q hq => hp q (mem_insert_of_mem hq)) (fun q hq => hd q (mem_insert_of_mem hq)))

def dyadicPrimes (j : ℕ) : Finset ℕ :=
  (Ioc (2^j) (2^(j+1))).filter Nat.Prime

/-- An elementary prime-count bound on a dyadic interval, using one binomial coefficient. -/
theorem prime_count_dyadic (j : ℕ) : j * (dyadicPrimes j).card ≤ 2^(j+1) := by
  let m := 2^j
  have h2 : 2^(j+1) = m+m := by dsimp [m]; rw [pow_succ]; ring
  have hPrime (p : ℕ) (hp : p ∈ dyadicPrimes j) : p.Prime := (mem_filter.mp hp).2
  have hBand (p : ℕ) (hp : p ∈ dyadicPrimes j) : m < p ∧ p ≤ m+m := by
    have h := mem_Ioc.mp (mem_filter.mp hp).1
    rwa [h2] at h
  have hDiv := product_distinct_primes_dvd (dyadicPrimes j) m.centralBinom hPrime
    (fun p hp => prime_dvd_center (hPrime p hp) (hBand p hp).1 (hBand p hp).2)
  have hLess : 2^(j*(dyadicPrimes j).card) ≤ 2^(m+m) := calc
    _ = ∏ _p ∈ dyadicPrimes j, m := by simp [m, pow_mul]
    _ ≤ ∏ p ∈ dyadicPrimes j, p := prod_le_prod' (fun p hp => (hBand p hp).1.le)
    _ ≤ m.centralBinom := Nat.le_of_dvd (Nat.centralBinom_pos _) hDiv
    _ ≤ _ := by rw [Nat.centralBinom_eq_two_mul_choose, two_mul]; exact Nat.choose_le_two_pow _ _
  rw [h2]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hLess

#print axioms single_copy_geometric
#print axioms prime_count_dyadic

end Erdos396ModeratePrimeTails

