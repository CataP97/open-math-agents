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

namespace Erdos396SquareCover

-- Square cover and offset lemmas from @physbuzz in PR #41708.
open Finset

/-- The interval (N/(j+1), N/j] has enough space for all multiples of (j+1)^2. -/
theorem square_step (N j : ℕ) (hj : 0 < j) :
    N/(j+1) + N/(j+1)^2 ≤ N/j := by
  apply (Nat.le_div_iff_mul_le hj).mpr
  have h:=Nat.div_mul_le_self (N/(j+1)) (j+1)
  rw [Nat.div_div_eq_div_mul, ←pow_two] at h
  have h' := Nat.div_mul_le_self N (j+1)
  nlinarith only [h,h',Nat.zero_le (N/(j+1)^2)]

theorem square_telescope (N T l : ℕ) (hT : 0 < T) :
    (∑ j ∈ range l, N/(T+j+1)^2) + N/(T+l) ≤ N/T := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ]
    have step:=square_step N (T+l) (by omega)
    rw [show T+(l+1)=T+l+1 by omega]
    omega

/-- Every width-k window containing a square with base above T belongs to
an explicit exceptional set of size at most k floor(N/T). -/
theorem square_cover (N T k : ℕ) (hT : 0 < T) :
    ∃ E : Finset ℕ, E.card ≤ k*(N/T) ∧ ∀ n < N, k ≤ n →
      ∀ i < k, ∀ p : ℕ, T < p → p^2 ∣ n-i → n ∈ E := by
  let run:=fun i j : ℕ => (Icc 1 (N/(T+j+1)^2)).image (fun q => i+(T+j+1)^2*q)
  let line:=fun i : ℕ => (range N).biUnion (run i)
  refine ⟨(range k).biUnion line,?_,?_⟩
  · calc
      _ ≤ ∑ i ∈ range k, (line i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ range k, N/T := sum_le_sum (fun i _ => by
        calc
          (line i).card ≤ ∑ j ∈ range N, (run i j).card := card_biUnion_le
          _ ≤ ∑ j ∈ range N, N/(T+j+1)^2 := sum_le_sum (fun j _ => by
            simpa [run,Nat.card_Icc] using (card_image_le (s:=Icc 1 (N/(T+j+1)^2))
              (f:=fun q => i+(T+j+1)^2*q)))
          _ ≤ N/T := (Nat.le_add_right _ _).trans (square_telescope N T N hT))
      _ = k*(N/T) := by simp
  · intro n hn hkn i hi p hp hd
    obtain ⟨q,hq⟩:=hd
    have pi : 0 < n-i := by omega
    have hprod : 0 < p^2*q := hq ▸ pi
    have hqpos : 0 < q := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at hprod
    have pp:=Nat.le_of_dvd pi (show p ∣ n-i from dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) ⟨q,hq⟩)
    let j:=p-(T+1)
    have ej : T+j+1=p := by dsimp [j];omega
    have jn : j<N := by dsimp [j];omega
    refine mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_biUnion.mpr ⟨j,mem_range.mpr jn,?_⟩⟩
    apply mem_image.mpr
    refine ⟨q,mem_Icc.mpr ⟨hqpos,?_⟩,?_⟩
    · rw [ej]
      apply (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < p) 2)).mpr
      rw [Nat.mul_comm,←hq]
      omega
    · rw [ej,←hq]
      omega

theorem divisor_offset {p n : ℕ} (hp : p.Prime) (w : ℕ) (h : p ∣ n.descFactorial w) :
    ∃ i < w, p ∣ n-i := by
  induction w with
  | zero => exact (hp.not_dvd_one (by simpa using h)).elim
  | succ w ih =>
    rw [Nat.descFactorial_succ] at h
    rcases hp.dvd_mul.mp h with last|prev
    · exact ⟨w,by omega,last⟩
    · obtain ⟨i,hi,hd⟩:=ih prev
      exact ⟨i,by omega,hd⟩

/-- A prime larger than the window cannot divide two separate terms. A square
required by the product is therefore required by one of its terms. -/
theorem square_offset {p n : ℕ} (hp : p.Prime) (w : ℕ) (hn : w ≤ n) (hw : w < p)
    (div : p^2 ∣ n.descFactorial w) : ∃ i < w, p^2 ∣ n-i := by
  induction w with
  | zero =>
    have bad : p ∣ 1 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans (by simpa using div)
    exact (hp.not_dvd_one bad).elim
  | succ w ih =>
    rw [Nat.descFactorial_succ] at div
    by_cases h : p ∣ n-w
    · have other : ¬p ∣ n.descFactorial w := by
        intro hd
        obtain ⟨i,hi,hit⟩:=divisor_offset hp w hd
        have hsum : p ∣ (n-w)+(w-i) := by rwa [show n-w+(w-i)=n-i by omega]
        have dd:=(Nat.dvd_add_right h).mp hsum
        have := Nat.le_of_dvd (show 0 < w-i by omega) dd
        omega
      exact ⟨w,by omega,((hp.coprime_iff_not_dvd.mpr other).pow_left 2).dvd_of_dvd_mul_right div⟩
    · obtain ⟨i,hi,hit⟩:=ih (by omega) (by omega)
        (((hp.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_left div)
      exact ⟨i,by omega,hit⟩

end Erdos396SquareCover

namespace Erdos396ModeratePrimeTails

open Finset

private def digit (n p j : ℕ) : ℕ := n / p ^ j % p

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

private theorem one_supply_of_high_digit {n p j : ℕ} (hp : p.Prime)
    (h : (p + 1) / 2 ≤ digit n p j) : 0 < n.centralBinom.factorization p := by
  let M := j + n + n + 2
  have hlog : Nat.log p (n+n) < M :=
    (Nat.log_le_self p (n+n)).trans_lt (by dsimp [M]; omega)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  apply card_pos.mpr
  exact ⟨j+1, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by dsimp [M]; omega⟩,
    high_digit_carries (by omega)⟩⟩

private def lowDigits (p h : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => (range h ×ˢ lowDigits p h k).image fun x => p*x.2+x.1

private theorem card_lowDigits_le (p h k : ℕ) : (lowDigits p h k).card ≤ h^k := by
  induction k with
  | zero => simp [lowDigits]
  | succ k ih =>
    rw [lowDigits, pow_succ']
    exact card_image_le.trans (by
      rw [card_product, card_range]
      exact Nat.mul_le_mul_left _ ih)

private theorem mem_lowDigits {p h k x : ℕ} (hp : 0 < p) (hx : x < p^k)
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

private theorem digit_mod_pow {p L n j : ℕ} (hj : j < L) :
    digit (n % p^L) p j = digit n p j := by
  unfold digit
  rw [← Nat.sub_add_cancel hj.le, pow_add, Nat.mod_mul_left_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))

private theorem card_periodic_le (R : Finset ℕ) (M N : ℕ) :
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

private theorem prime_divides_offset {p n : ℕ} (hp : p.Prime) :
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

private theorem offset_eq_remainder {p n i : ℕ} (hin : i ≤ n)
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


private theorem dyadic_index_mem {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    p ∈ dyadicPrimes (Nat.log 2 (p-1)) := by
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, hp⟩
  · exact (Nat.pow_log_le_self 2 (show p-1 ≠ 0 by omega)).trans_lt (by omega)
  · have h := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (p-1)
    omega

private theorem dyadic_index_bound {p N d j : ℕ} (hN : N ≠ 0)
    (hd : 0 < d) (hp : p ∈ dyadicPrimes j) (hCut : p^d ≤ N) :
    j ≤ Nat.log 2 N / d := by
  apply (Nat.le_div_iff_mul_le hd).mpr
  apply (Nat.le_log_iff_pow_le (by decide : 1 < (2 : ℕ)) hN).mpr
  rw [pow_mul]
  exact (Nat.pow_le_pow_left (mem_Ioc.mp (mem_filter.mp hp).1).1.le _).trans hCut

private theorem square_linear_le_pow (r : ℕ) : (2*r+3)^2 ≤ 13*2^r := by
  induction r with
  | zero => decide
  | succ r ih =>
    by_cases hz : r = 0
    · rw [hz]
      decide
    · have hR : 1 ≤ r := by omega
      have hSq := Nat.mul_le_mul hR hR
      calc
        _ ≤ 2*(2*r+3)^2 := by nlinarith only [hR,hSq]
        _ ≤ 2*(13*2^r) := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [pow_succ]; ring

private theorem single_copy_dyadic_point {p N w d j : ℕ}
    (hN : N ≠ 0) (hd : 2 ≤ d) (hj : 0 < j)
    (hp : p ∈ dyadicPrimes j) (hw : w ≤ p) (hCut : p^d ≤ N) :
    (singleCopyFailures N w p).card * p * (Nat.log 2 N)^2 ≤ 26*N*w*(j+1)^2 := by
  let b := Nat.log 2 N
  let m := b/(j+1)
  let r := (m-1)/2
  have hP := (mem_filter.mp hp).2
  have hBand := mem_Ioc.mp (mem_filter.mp hp).1
  have hp3 : 3 ≤ p := by
    have hLo : 2 ≤ 2^j := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ j by omega)
    omega
  have hJD : j*d ≤ b := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp
    (dyadic_index_bound hN (by omega) hp hCut)
  have hJ2 := (Nat.mul_le_mul_left j hd).trans hJD
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le (Nat.succ_pos j)).mpr (by omega)
  have hLo : 2*r+1 ≤ m := by dsimp [r]; omega
  have hHi : m+1 ≤ 2*r+3 := by dsimp [r]; omega
  have hmMul : (j+1)*m ≤ b := by
    simpa only [Nat.mul_comm] using Nat.div_mul_le_self b (j+1)
  have hBudget : (j+1)*(2*r+1) ≤ b := (Nat.mul_le_mul_left _ hLo).trans hmMul
  have hPeriod : p^(2*r+1) ≤ N := calc
    _ ≤ (2^(j+1))^(2*r+1) := Nat.pow_le_pow_left hBand.2 _
    _ = 2^((j+1)*(2*r+1)) := (pow_mul _ _ _).symm
    _ ≤ 2^b := Nat.pow_le_pow_right (by decide) hBudget
    _ ≤ N := Nat.pow_log_le_self 2 hN
  have hF := single_copy_geometric hP hp3 hw hPeriod
  have hbnd : b < (m+1)*(j+1) := calc
    b = (j+1)*m + b%(j+1) := (Nat.div_add_mod b (j+1)).symm
    _ < (j+1)*m + (j+1) := Nat.add_lt_add_left (Nat.mod_lt _ (Nat.succ_pos j)) _
    _ = _ := by ring
  have hBSq : b^2 ≤ (13*2^r)*(j+1)^2 := calc
    _ ≤ ((m+1)*(j+1))^2 := Nat.pow_le_pow_left hbnd.le _
    _ ≤ ((2*r+3)*(j+1))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hHi) _
    _ = (2*r+3)^2*(j+1)^2 := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_right _ (square_linear_le_pow r)
  calc
    _ ≤ ((singleCopyFailures N w p).card*p)*((13*2^r)*(j+1)^2) :=
      Nat.mul_le_mul_left _ hBSq
    _ = ((singleCopyFailures N w p).card*p*2^r)*(13*(j+1)^2) := by ring
    _ ≤ (2*N*w)*(13*(j+1)^2) := Nat.mul_le_mul_right _ hF
    _ = _ := by ring



private noncomputable def activePrimes (N T d j : ℕ) : Finset ℕ := by
  classical
  exact (dyadicPrimes j).filter fun p => T < p ∧ p^d ≤ N

private noncomputable def bandCount (N w T d j : ℕ) : ℕ :=
  ∑ p ∈ activePrimes N T d j, (singleCopyFailures N w p).card

private theorem single_copy_dyadic_band {N w T d j : ℕ} (hN : N ≠ 0)
    (hd : 2 ≤ d) (hj : 0 < j) (hTw : w ≤ T) :
    (Nat.log 2 N)^2 * bandCount N w T d j ≤ 208*N*w*j := by
  classical
  let s := activePrimes N T d j
  let b := Nat.log 2 N
  let c := bandCount N w T d j
  let R := 26*N*w*(j+1)^2
  have hCard : j*s.card ≤ 2^(j+1) := by
    apply le_trans (Nat.mul_le_mul_left j ?_) (prime_count_dyadic j)
    exact card_filter_le _ _
  have hEach (p : ℕ) (hp : p ∈ s) :
      2^j * (b^2 * (singleCopyFailures N w p).card) ≤ R := by
    obtain ⟨hBand, hpT, hPd⟩ := mem_filter.mp hp
    have hLower := (mem_Ioc.mp (mem_filter.mp hBand).1).1
    calc
      _ ≤ p * (b^2 * (singleCopyFailures N w p).card) := Nat.mul_le_mul_right _ hLower.le
      _ = (singleCopyFailures N w p).card * p * b^2 := by ring
      _ ≤ R := single_copy_dyadic_point hN hd hj hBand (hTw.trans hpT.le) hPd
  have hSum : 2^j * (b^2*c) ≤ s.card*R := calc
    _ = ∑ p ∈ s, 2^j*(b^2*(singleCopyFailures N w p).card) := by
      dsimp [c, bandCount, s]
      rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ ∑ _p ∈ s, R := sum_le_sum hEach
    _ = _ := by simp
  have hJBound : j*(b^2*c) ≤ 2*R := by
    refine Nat.le_of_mul_le_mul_left (c := 2^j) ?_ (pow_pos (by decide : 0 < (2 : ℕ)) _)
    calc
      _ = j*(2^j*(b^2*c)) := by ring
      _ ≤ j*(s.card*R) := Nat.mul_le_mul_left _ hSum
      _ = (j*s.card)*R := by ring
      _ ≤ 2^(j+1)*R := Nat.mul_le_mul_right _ hCard
      _ = _ := by rw [pow_succ]; ring
  refine Nat.le_of_mul_le_mul_left (c := j) ?_ hj
  have hJSq : (j+1)^2 ≤ 4*j^2 := calc
    _ ≤ (2*j)^2 := Nat.pow_le_pow_left (by omega) _
    _ = _ := by ring
  calc
    _ ≤ 2*R := hJBound
    _ = (52*N*w)*(j+1)^2 := by dsimp [R]; ring
    _ ≤ (52*N*w)*(4*j^2) := Nat.mul_le_mul_left _ hJSq
    _ = _ := by ring

noncomputable def singleCopyTail (N w T d : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter fun n => w ≤ n ∧ ∃ p, p.Prime ∧ T < p ∧ p^d ≤ N ∧
    (n.descFactorial w).factorization p = 1 ∧ n.centralBinom.factorization p = 0

/-- The failure count for simple prime factors below a fixed cutoff N^(1/d)
is bounded by 208*w*N/d^2, uniformly in N. -/
theorem single_copy_tail_bound {N w T d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d)
    (hT : 2 ≤ T) (hTw : w ≤ T) :
    d^2 * (singleCopyTail N w T d).card ≤ 208*N*w := by
  classical
  let b := Nat.log 2 N
  let B := Icc 1 (b/d)
  let F := singleCopyTail N w T d
  let U (j : ℕ) := (activePrimes N T d j).biUnion (singleCopyFailures N w)
  have hCover : F ⊆ B.biUnion U := by
    intro n hn
    obtain ⟨hnR, hnW, p, hp, hpT, hpD, hp1, hp0⟩ := mem_filter.mp hn
    let j := Nat.log 2 (p-1)
    have hp3 : 3 ≤ p := by omega
    have hj : 1 ≤ j := (Nat.le_log_iff_pow_le (by decide : 1 < (2 : ℕ)) (by omega)).mpr
      (by simp; omega)
    have hMem : p ∈ dyadicPrimes j := dyadic_index_mem hp hp3
    have hjd : j ≤ b/d := dyadic_index_bound (by omega) (by omega) hMem hpD
    exact mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj,hjd⟩, mem_biUnion.mpr
      ⟨p, mem_filter.mpr ⟨hMem,hpT,hpD⟩, mem_filter.mpr ⟨hnR,hnW,hp1,hp0⟩⟩⟩
  have hCard : B.card = b/d := by simp [B, Nat.card_Icc]
  have hBound : b^2 * F.card ≤ (208*N*w)*(b/d)^2 := calc
    _ ≤ b^2*(B.biUnion U).card := Nat.mul_le_mul_left _ (card_le_card hCover)
    _ ≤ b^2 * ∑ j ∈ B, (U j).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ j ∈ B, b^2*(U j).card := Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ B, b^2*bandCount N w T d j := by
      apply sum_le_sum
      intro j _
      exact Nat.mul_le_mul_left _ card_biUnion_le
    _ ≤ ∑ j ∈ B, 208*N*w*j := by
      apply sum_le_sum
      intro j hj
      exact single_copy_dyadic_band (by omega) hd (mem_Icc.mp hj).1 hTw
    _ ≤ ∑ _j ∈ B, 208*N*w*(b/d) := by
      apply sum_le_sum
      intro j hj
      exact Nat.mul_le_mul_left _ (mem_Icc.mp hj).2
    _ = _ := by simp [hCard, pow_two]; ring
  have hB : 0 < b := (Nat.le_log_iff_pow_le (by decide : 1 < (2 : ℕ)) (by omega)).mpr (by simpa using hN)
  have hDiv := Nat.pow_le_pow_left (Nat.div_mul_le_self b d) 2
  rw [mul_pow] at hDiv
  refine Nat.le_of_mul_le_mul_left (c := b^2) ?_ (pow_pos hB _)
  calc
    _ = d^2*(b^2*F.card) := by ring
    _ ≤ d^2*((208*N*w)*(b/d)^2) := Nat.mul_le_mul_left _ hBound
    _ = ((b/d)^2*d^2)*(208*N*w) := by ring
    _ ≤ b^2*(208*N*w) := Nat.mul_le_mul_right _ hDiv

#print axioms single_copy_tail_bound


private theorem top_digit_is_carry {n p j : ℕ} (hp : 2 ≤ p)
    (hd : digit n p j = p - 1) :
    p^(j+1) ≤ n%p^(j+1) + n%p^(j+1) := by
  apply high_digit_carries
  rw [hd]
  omega

private theorem top_digit_count_le_supply {p : ℕ} (hp : p.Prime) (n B : ℕ) :
    ((range B).filter fun j => digit n p j = p - 1).card ≤ n.centralBinom.factorization p := by
  let L := B + n + n + 2
  have hlog : Nat.log p (n + n) < L :=
    (Nat.log_le_self p (n + n)).trans_lt (by dsimp [L]; omega)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  apply card_le_card_of_injOn (fun j : ℕ => j + 1)
  · intro j hj
    obtain ⟨hj, hd⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by change 1 ≤ j + 1; omega, ?_⟩, top_digit_is_carry hp.two_le hd⟩
    change j + 1 < L
    have hjB := mem_range.mp hj
    dsimp [L]
    omega
  · intro j _ l _ h
    change j + 1 = l + 1 at h
    omega

private def avoidTop (p B : ℕ) : Finset ℕ := lowDigits p (p-1) B

private theorem card_avoidTop_le (p B : ℕ) : (avoidTop p B).card ≤ (p - 1) ^ B :=
  card_lowDigits_le p (p-1) B

private theorem mem_avoidTop_of_digits {p B x : ℕ} (hp : 2 ≤ p) (hx : x < p^B)
    (h : ∀ j < B, digit x p j ≠ p - 1) : x ∈ avoidTop p B := by
  apply mem_lowDigits (by omega) hx
  intro j hj
  have hBound : digit x p j < p := Nat.mod_lt _ (by omega)
  have hNe := h j hj
  omega

private def blockResidues (p s B : ℕ) : Finset ℕ :=
  (range (p ^ s) ×ˢ avoidTop p B).image fun x => p ^ s * x.2 + x.1

private theorem card_blockResidues_le (p s B : ℕ) :
    (blockResidues p s B).card ≤ p ^ s * (p - 1) ^ B := by
  exact card_image_le.trans (by
    rw [card_product, card_range]
    exact Nat.mul_le_mul_left _ (card_avoidTop_le p B))

private theorem mem_blockResidues_of_digits {p B n s : ℕ} (hp : 2 ≤ p)
    (h : ∀ j < B, digit n p (s + j) ≠ p - 1) :
    n % p ^ (s + B) ∈ blockResidues p s B := by
  let x := n % p ^ (s + B)
  let y := x / p ^ s
  have hy : y = n / p ^ s % p ^ B := by
    dsimp [y, x]
    rw [pow_add, Nat.mod_mul_right_div_self]
  have hp0 : 0 < p := by omega
  have hYLt : y < p ^ B := hy ▸ Nat.mod_lt _ (pow_pos hp0 _)
  have hYgood (j : ℕ) (hj : j < B) : digit y p j ≠ p - 1 := by
    rw [hy, digit_mod_pow hj]
    simpa only [digit, Nat.div_div_eq_div_mul, ← pow_add] using h j hj
  refine mem_image.mpr ⟨(x % p ^ s, y), mem_product.mpr ⟨?_, ?_⟩, Nat.div_add_mod x (p ^ s)⟩
  · exact mem_range.mpr (Nat.mod_lt _ (pow_pos hp0 _))
  · exact mem_avoidTop_of_digits hp hYLt hYgood

private theorem exists_block_if_supply_small {p n B K : ℕ} (hp : p.Prime) (hB : 0 < B)
    (hSupply : n.centralBinom.factorization p < K) :
    ∃ i ∈ range K, ∀ j < B, digit n p (i * B + j) ≠ p - 1 := by
  classical
  by_contra! no
  have hit (i : Fin K) : ∃ j, j < B ∧ digit n p (i.val * B + j) = p - 1 :=
    no _ (mem_range.mpr i.isLt)
  choose f hf hHit using hit
  let g (i : Fin K) := i.val * B + f i
  have hCard : (univ : Finset (Fin K)).card ≤
      ((range (K * B)).filter fun j => digit n p j = p - 1).card := by
    apply card_le_card_of_injOn g
    · intro i _
      have hEnd := Nat.mul_le_mul_right B (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at hEnd
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp [g]; have := hf i; omega), hHit i⟩
    · intro i _ j _ hEq
      have hg (l : Fin K) : g l / B = l.val := by
        dsimp [g]
        rw [Nat.mul_comm l.val, Nat.mul_add_div hB, Nat.div_eq_of_lt (hf l), Nat.add_zero]
      exact Fin.ext ((hg i).symm.trans ((congrArg (fun m => m / B) hEq).trans (hg j)))
  have hS := hCard.trans (top_digit_count_le_supply hp n (K * B))
  simp only [card_univ, Fintype.card_fin] at hS
  exact (not_le_of_gt hSupply) hS

private theorem scaled_card_periodic_le (R : Finset ℕ) {M N C : ℕ}
    (hN : M ≤ N) (hR : 2 * C * R.card ≤ M) :
    C * ((range N).filter fun n => n % M ∈ R).card ≤ N := by
  have hh := Nat.mul_le_mul_left (2 * C) (card_periodic_le R M N)
  have ht := Nat.mul_le_mul_left (N / M + 1) hR
  have hu := Nat.div_mul_le_self N M
  have hUpper : (N / M + 1) * M ≤ 2 * N := by
    rw [Nat.add_mul, one_mul]
    omega
  have hh' : 2 * (C * ((range N).filter fun n => n % M ∈ R).card) ≤
      (N / M + 1) * (2 * C * R.card) := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hh
  exact Nat.le_of_mul_le_mul_left (hh'.trans (ht.trans hUpper)) (by decide)

private theorem linear_pow_le (u B : ℕ) : (B + u) * u ^ B ≤ u * (u + 1) ^ B := by
  induction B with
  | zero => simp
  | succ b ih =>
    have h : (b + 1 + u) * u ≤ (b + u) * (u + 1) := by
      nlinarith only [Nat.zero_le b]
    calc
      _ = ((b + 1 + u) * u) * u ^ b := by rw [pow_succ']; ring
      _ ≤ ((b + u) * (u + 1)) * u ^ b := Nat.mul_le_mul_right _ h
      _ = ((b + u) * u ^ b) * (u + 1) := by ring
      _ ≤ (u * (u + 1) ^ b) * (u + 1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ, Nat.mul_assoc]

private theorem eventually_small_supply {p : ℕ} (hp : p.Prime) (K C : ℕ) :
    ∃ L : ℕ, ∀ N ≥ L,
      C * ((range N).filter fun n => n.centralBinom.factorization p < K).card ≤ N := by
  classical
  let B := 2 * C * K * (p - 1) + 1
  have hB : 0 < B := Nat.succ_pos _
  have hp' : 0 < p - 1 := by have := hp.two_le; omega
  have hPower : 2 * C * K * (p - 1) ^ B ≤ p ^ B := by
    have hLp := linear_pow_le (p - 1) B
    rw [show p - 1 + 1 = p by have := hp.two_le; omega] at hLp
    have hB' : 2 * C * K * (p - 1) ≤ B + (p - 1) := by dsimp [B]; omega
    have h := (Nat.mul_le_mul_right ((p - 1)^B) hB').trans hLp
    have h' : (p - 1) * (2 * C * K * (p - 1) ^ B) ≤ (p - 1) * p^B := by
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
    exact Nat.le_of_mul_le_mul_left h' hp'
  let E (N i : ℕ) := (range N).filter fun n => n % p ^ (i * B + B) ∈ blockResidues p (i * B) B
  refine ⟨p ^ (K * B), fun N hN => ?_⟩
  have hSub : ((range N).filter fun n => n.centralBinom.factorization p < K) ⊆ (range K).biUnion (E N) := by
    intro n hn
    obtain ⟨hnR, hnS⟩ := mem_filter.mp hn
    obtain ⟨i, hi, hd⟩ := exists_block_if_supply_small hp hB hnS
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hnR, mem_blockResidues_of_digits hp.two_le hd⟩⟩
  have hScale i (hi : i ∈ range K) : (C * K) * (E N i).card ≤ N := by
    apply scaled_card_periodic_le _
    · apply le_trans (b := p ^ (K * B)) _ hN
      have h := Nat.mul_le_mul_right B (Nat.succ_le_of_lt (mem_range.mp hi))
      rw [Nat.succ_mul] at h
      exact Nat.pow_le_pow_right hp.pos h
    · calc
        _ ≤ 2 * (C * K) * (p ^ (i * B) * (p - 1) ^ B) :=
          Nat.mul_le_mul_left _ (card_blockResidues_le _ _ _)
        _ = p ^ (i * B) * (2 * C * K * (p - 1) ^ B) := by ring
        _ ≤ p ^ (i * B) * p ^ B := Nat.mul_le_mul_left _ hPower
        _ = _ := (pow_add _ _ _).symm
  by_cases hK : K = 0
  · simp [hK]
  have hsum : (C * K) * ((range K).biUnion (E N)).card ≤ K * N := by
    calc
      _ ≤ (C * K) * ∑ i ∈ range K, (E N i).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i ∈ range K, (C * K) * (E N i).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ range K, N := sum_le_sum hScale
      _ = _ := by simp
  have hfinal : K * (C * ((range K).biUnion (E N)).card) ≤ K * N := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hsum
  exact (Nat.mul_le_mul_left _ (card_le_card hSub)).trans
    (Nat.le_of_mul_le_mul_left hfinal (Nat.pos_of_ne_zero hK))

private theorem eventually_large_demand {p : ℕ} (hp : p.Prime) (W C : ℕ) :
    ∃ K L : ℕ, ∀ N ≥ L,
      C * ((range N).filter fun n => W * K < (n.descFactorial W).factorization p).card ≤ N := by
  classical
  let K := 2 * C * W + W + 1
  have hBig : K < p ^ K :=
    (show K < 2 ^ K from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp.two_le K)
  have hWK : W ≤ K := by dsimp [K]; omega
  have hCK : 2 * C * W ≤ K := by dsimp [K]; omega
  refine ⟨K, p ^ K, fun N hN => ?_⟩
  have hSub : ((range N).filter fun n => W * K < (n.descFactorial W).factorization p) ⊆
      ((range N).filter fun n => n % p ^ K ∈ range W) := by
    intro n hn
    obtain ⟨hnR, hBigDem⟩ := mem_filter.mp hn
    have hWn : W ≤ n := by
      by_contra! h
      simp [Nat.descFactorial_of_lt h] at hBigDem
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod
      (fun i hi => (Nat.sub_pos_of_lt ((mem_range.mp hi).trans_le hWn)).ne'),
      Finsupp.finsetSum_apply] at hBigDem
    have hHit : ∃ i ∈ range W, K < (n-i).factorization p := by
      by_contra! hNone
      have h := sum_le_card_nsmul (range W) (fun i => (n-i).factorization p) K hNone
      simp only [card_range, nsmul_eq_mul] at h
      exact (not_lt_of_ge h) hBigDem
    obtain ⟨i, hi, hiV⟩ := hHit
    have hiW := mem_range.mp hi
    have hiLT := hiW.trans_le hWn
    have hiD := (hp.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt hiLT).ne').mpr hiV.le
    have hMod : i % p ^ K = n % p ^ K := Nat.modEq_of_dvd' hiLT.le hiD
    rw [Nat.mod_eq_of_lt (hiW.trans_le (hWK.trans hBig.le))] at hMod
    exact mem_filter.mpr ⟨hnR, hMod ▸ hi⟩
  refine (Nat.mul_le_mul_left C (card_le_card hSub)).trans
    (scaled_card_periodic_le (range W) hN ?_)
  rw [card_range]
  exact hCK.trans hBig.le

private theorem eventually_fixed_prime {p : ℕ} (hp : p.Prime) (W C : ℕ) :
    ∃ L : ℕ, ∀ N ≥ L, C * ((range N).filter fun n =>
      n.centralBinom.factorization p < (n.descFactorial W).factorization p).card ≤ N := by
  classical
  obtain ⟨K, L₁, hDemand⟩ := eventually_large_demand hp W (2 * C)
  obtain ⟨L₂, hSupply⟩ := eventually_small_supply hp (W * K) (2 * C)
  refine ⟨max L₁ L₂, fun N hN => ?_⟩
  let S := (range N).filter fun n => n.centralBinom.factorization p < W * K
  let D := (range N).filter fun n => W * K < (n.descFactorial W).factorization p
  let F := (range N).filter fun n => n.centralBinom.factorization p < (n.descFactorial W).factorization p
  have hin : F ⊆ S ∪ D := by
    intro n hn
    obtain ⟨hnR, hnLt⟩ := mem_filter.mp hn
    by_cases hd : W * K < (n.descFactorial W).factorization p
    · exact mem_union_right _ (mem_filter.mpr ⟨hnR, hd⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hnR, by omega⟩)
  have hsum := Nat.mul_le_mul_left (2 * C) ((card_le_card hin).trans (card_union_le S D))
  rw [Nat.mul_add, Nat.mul_assoc] at hsum
  have hs : 2 * C * S.card ≤ N := hSupply N ((le_max_right _ _).trans hN)
  have hd : 2 * C * D.card ≤ N := hDemand N ((le_max_left _ _).trans hN)
  change C * F.card ≤ N
  omega

/-- For any fixed window width and finite prime set, the endpoints failing
any of those prime comparisons have density zero. The estimate uses only
finite residue counts and Kummer's carry formula. -/
theorem finite_prime_failures_density_zero (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (W C : ℕ) :
    ∃ L : ℕ, ∀ N ≥ L, C * ((range N).filter fun n => ∃ p ∈ P,
      n.centralBinom.factorization p < (n.descFactorial W).factorization p).card ≤ N := by
  classical
  by_cases hEmpty : P = ∅
  · subst P
    exact ⟨0, by simp⟩
  have hEach (p : ℕ) (hp : p ∈ P) := eventually_fixed_prime (hP p hp) W (C * P.card)
  choose L hL using hEach
  -- The witness function can depend on the membership proof.
  let cutoff (p : ℕ) := if hp : p ∈ P then L p hp else 0
  refine ⟨P.sup cutoff, fun N hN => ?_⟩
  let F (p : ℕ) := (range N).filter fun n =>
    n.centralBinom.factorization p < (n.descFactorial W).factorization p
  have hSub : ((range N).filter fun n => ∃ p ∈ P,
      n.centralBinom.factorization p < (n.descFactorial W).factorization p) ⊆ P.biUnion F := by
    intro n hn
    obtain ⟨hnR, p, hp, hbad⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hnR, hbad⟩⟩
  have hTotal : (C * P.card) * (P.biUnion F).card ≤ P.card * N := by
    calc
      _ ≤ (C * P.card) * ∑ p ∈ P, (F p).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p ∈ P, (C * P.card) * (F p).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _p ∈ P, N := by
        apply sum_le_sum
        intro p hp
        have h := (Finset.le_sup (s := P) (f := cutoff) hp).trans hN
        exact hL p hp N (by simpa [cutoff, hp] using h)
      _ = _ := by simp
  have hScaled : P.card * (C * (P.biUnion F).card) ≤ P.card * N := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hTotal
  exact (Nat.mul_le_mul_left _ (card_le_card hSub)).trans
    (Nat.le_of_mul_le_mul_left hScaled (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)))


/-- For every sufficiently large fixed d the full valuation failures at
primes up to N^(1/d) occupy at most 1/(2d) of a window's endpoints. -/
theorem moderate_failures_density (w : ℕ) : (by
    classical
    exact ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ L : ℕ, ∀ N ≥ L,
      (2*d) * ((range N).filter (fun n => w ≤ n ∧
        ∃ p : ℕ, p.Prime ∧ p^d ≤ N ∧
          n.centralBinom.factorization p < (n.descFactorial w).factorization p)).card ≤ N : Prop) := by
  classical
  refine ⟨max 2 (6*208*w), ?_⟩
  intro d hd
  have hd2 := (le_max_left _ _).trans hd
  have hdw := (le_max_right _ _).trans hd
  let T := 6*d*w+w+2
  have hT : 2 ≤ T := by dsimp [T]; omega
  have hTw : w ≤ T := by dsimp [T]; omega
  have hTScale : 6*d*w ≤ T := by dsimp [T]; omega
  let small := (range (T+1)).filter Nat.Prime
  have hPrime (p : ℕ) (hp : p ∈ small) : p.Prime := (mem_filter.mp hp).2
  obtain ⟨L, hL⟩ := finite_prime_failures_density_zero small hPrime w (6*d)
  refine ⟨max 2 L, fun N hN => ?_⟩
  have hN2 := (le_max_left _ _).trans hN
  let A := (range N).filter fun n => ∃ p ∈ small,
    n.centralBinom.factorization p < (n.descFactorial w).factorization p
  have hA : (6*d)*A.card ≤ N := hL N ((le_max_right _ _).trans hN)
  obtain ⟨E, hCap, hSquare⟩ := Erdos396SquareCover.square_cover N T w (by omega)
  have hE : (6*d)*E.card ≤ N := calc
    _ ≤ (6*d)*(w*(N/T)) := Nat.mul_le_mul_left _ hCap
    _ = (6*d*w)*(N/T) := by ring
    _ ≤ T*(N/T) := Nat.mul_le_mul_right _ hTScale
    _ ≤ N := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  let D := singleCopyTail N w T d
  have hD0 : d^2*D.card ≤ 208*N*w := single_copy_tail_bound hN2 hd2 hT hTw
  have hD : (6*d)*D.card ≤ N := by
    refine Nat.le_of_mul_le_mul_left (c := d) ?_ (by omega)
    calc
      _ = 6*(d^2*D.card) := by ring
      _ ≤ 6*(208*N*w) := Nat.mul_le_mul_left _ hD0
      _ = N*(6*208*w) := by ring
      _ ≤ N*d := Nat.mul_le_mul_left _ hdw
      _ = _ := by ring
  let F := (range N).filter (fun n => w ≤ n ∧
    ∃ p : ℕ, p.Prime ∧ p^d ≤ N ∧
      n.centralBinom.factorization p < (n.descFactorial w).factorization p)
  have hSub : F ⊆ A ∪ E ∪ D := by
    intro n hn
    obtain ⟨hnR, hnW, p, hp, hpCut, hBad⟩ := mem_filter.mp hn
    by_cases hTp : p ≤ T
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨hnR,p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩,hBad⟩))
    by_cases hNeed : 2 ≤ (n.descFactorial w).factorization p
    · have hpSq := (hp.pow_dvd_iff_le_factorization (Nat.descFactorial_pos.mpr hnW).ne').mpr hNeed
      obtain ⟨i, hi, hd⟩ := Erdos396SquareCover.square_offset hp w hnW (by omega) hpSq
      exact mem_union_left _ (mem_union_right _ (hSquare n (mem_range.mp hnR) hnW
        i hi p (by omega) hd))
    · exact mem_union_right _ (mem_filter.mpr ⟨hnR,hnW,p,hp,by omega,hpCut,by omega,by omega⟩)
  have hCard : F.card ≤ A.card+E.card+D.card := calc
    _ ≤ (A ∪ E ∪ D).card := card_le_card hSub
    _ ≤ (A ∪ E).card + D.card := card_union_le ..
    _ ≤ _ := Nat.add_le_add_right (card_union_le ..) _
  refine Nat.le_of_mul_le_mul_left (c := 3) ?_ (by decide)
  change 3*((2*d)*F.card) ≤ 3*N
  calc
    _ = (6*d)*F.card := by ring
    _ ≤ (6*d)*(A.card+E.card+D.card) := Nat.mul_le_mul_left _ hCard
    _ = (6*d)*A.card+(6*d)*E.card+(6*d)*D.card := by ring
    _ ≤ _ := by omega

#print axioms moderate_failures_density


end Erdos396ModeratePrimeTails

namespace CutoffExactText

open Finset

def H1 : Prop := by
  classical
  exact ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ L : ℕ, ∀ N ≥ L,
    (2*d) * ((range N).filter (fun n => 18 ≤ n ∧
      ∃ p : ℕ, p.Prime ∧ p^d ≤ N ∧
        n.centralBinom.factorization p < (n.descFactorial 18).factorization p)).card ≤ N

theorem solution : H1 := Erdos396ModeratePrimeTails.moderate_failures_density 18

end CutoffExactText

#print axioms CutoffExactText.solution
