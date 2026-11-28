import QuadraticRootClasses
import Erdos396ModeratePrimeTails

/-! Uniform digit and square-demand counts in simple quadratic root classes. -/

namespace Erdos396QuadraticTails

open Finset Erdos396QuadraticPrimeDensity Erdos396SmallPrimeDensity
open Erdos396ModeratePrimeTails
  (digit digit_mod_pow one_supply_of_high_digit lowDigits mem_lowDigits card_lowDigits_le
   card_periodic_le prime_divides_offset offset_eq_remainder)

structure GoodPrime (A B C W p : ℕ) : Prop where
  prime : p.Prime
  width : W ≤ p
  leading : ¬p ∣ A
  unit_on_roots : ∀ r ∈ rootClasses A B C W p, ¬p ∣ 2*A*r+B

def digitCover (A B C W p b : ℕ) (R : Finset ℕ) : Finset ℕ :=
  (rootClasses A B C W p).biUnion fun r =>
    (residuePreimage p (quotientQuadratic A B C p r) b R).image fun u => r+p*u

theorem digitCover_card {A B C W p : ℕ} (h : GoodPrime A B C W p) (b : ℕ)
    (R : Finset ℕ) : (digitCover A B C W p b R).card ≤ 2*W*R.card := by
  let P := rootClasses A B C W p
  unfold digitCover
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _r ∈ P, R.card := by
      apply sum_le_sum
      intro r hr
      have hU := h.unit_on_roots r hr
      exact card_image_le.trans (by simpa using (quotient_fibers (C := C) h.prime hU).card b R)
    _ = P.card*R.card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (root_classes_card h.prime h.leading B C W)

private theorem quadratic_mod_eq {A B C t p : ℕ} :
    quadratic A B C (t%p) % p = quadratic A B C t % p := by
  have h : t%p ≡ t [MOD p] := by simp [Nat.ModEq]
  simpa only [quadratic,scaledQuadratic,one_mul,Nat.ModEq] using
    (((h.pow 2).mul_left A).add (h.mul_left B)).add_left C

theorem mem_digitCover {A B C W p t b : ℕ} (h : GoodPrime A B C W p) (R : Finset ℕ)
    (hLow : quadratic A B C t % p < W) (hHigh : quadratic A B C t / p % p^b ∈ R) :
    t % p^(b+1) ∈ digitCover A B C W p b R := by
  let r := t%p
  let u := t/p
  let x := t % p^(b+1)
  have hr : r ∈ rootClasses A B C W p := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ h.prime.pos),?_⟩
    change quadratic A B C (t%p) % p < W
    rwa [quadratic_mod_eq]
  have hU := h.unit_on_roots r hr
  have hPeriodic := quotient_fibers (C := C) h.prime hU
  have ht : t = r+p*u := by
    simpa only [r,u,Nat.add_comm] using (Nat.div_add_mod t p).symm
  have hQ : quadratic A B C t / p = quotientQuadratic A B C p r u := by
    conv_lhs => rw [ht]
    exact quotient_quadratic_eq h.prime.pos A B C r u
  have hu : u%p^b ∈ residuePreimage p (quotientQuadratic A B C p r) b R := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos h.prime.pos b)),?_⟩
    rw [hPeriodic.periodic,← hQ]
    exact hHigh
  have hXq : x/p = u%p^b := by dsimp [x,u]; rw [pow_succ',Nat.mod_mul_right_div_self]
  have hXr : x%p = r := Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))
  refine mem_biUnion.mpr ⟨r,hr,mem_image.mpr ⟨u%p^b,hu,?_⟩⟩
  rw [← hXq,← hXr,Nat.add_comm,Nat.div_add_mod]

private theorem count_residue_cover {F R : Finset ℕ} {N M K : ℕ} (hM : M ≤ N)
    (hSub : F ⊆ (range N).filter fun t => t%M ∈ R) (hK : R.card ≤ K) :
    F.card*M ≤ 2*N*K := by
  have hUpper : (N/M+1)*M ≤ 2*N := by
    have := Nat.div_mul_le_self N M
    rw [add_mul,one_mul]
    omega
  calc
    _ ≤ ((range N).filter fun t => t%M ∈ R).card*M :=
      Nat.mul_le_mul_right M (card_le_card hSub)
    _ ≤ ((N/M+1)*R.card)*M := Nat.mul_le_mul_right M (card_periodic_le R M N)
    _ = ((N/M+1)*M)*R.card := by ring
    _ ≤ (2*N)*R.card := Nat.mul_le_mul_right _ hUpper
    _ ≤ _ := Nat.mul_le_mul_left _ hK

private theorem high_digits_low_of_zero_supply {p n b : ℕ} (hp : p.Prime)
    (hSupply : n.centralBinom.factorization p = 0) :
    n/p % p^b ∈ lowDigits p ((p+1)/2) b := by
  refine mem_lowDigits hp.pos (Nat.mod_lt _ (pow_pos hp.pos _)) ?_
  intro j hj
  rw [digit_mod_pow hj]
  have h : digit n p (j+1) < (p+1)/2 := by
    by_contra! hBig
    have hCopy := one_supply_of_high_digit hp hBig
    omega
  simpa only [digit,Nat.div_div_eq_div_mul,← pow_succ'] using h

def simpleFailures (A B C W N p : ℕ) : Finset ℕ :=
  (range N).filter fun t =>
    let n := quadratic A B C t
    W ≤ n ∧ (n.descFactorial W).factorization p = 1 ∧ n.centralBinom.factorization p = 0

theorem simple_failure_period_bound {A B C W N p b : ℕ} (h : GoodPrime A B C W p)
    (hPeriod : p^(b+1) ≤ N) :
    (simpleFailures A B C W N p).card * p^(b+1) ≤ 4*N*W*((p+1)/2)^b := by
  let R := lowDigits p ((p+1)/2) b
  let F := digitCover A B C W p b R
  have hSub : simpleFailures A B C W N p ⊆ (range N).filter fun t => t % p^(b+1) ∈ F := by
    intro t ht
    obtain ⟨htRange,htW,hCopy,hZero⟩ := mem_filter.mp ht
    have hPos : (quadratic A B C t |>.descFactorial W |>.factorization p) ≠ 0 := by
      simpa only [hCopy] using (by decide : (1:ℕ) ≠ 0)
    obtain ⟨i,hi,hD⟩ := prime_divides_offset h.prime W (Nat.dvd_of_factorization_pos hPos)
    have hl := offset_eq_remainder (hi.trans_le htW).le (hi.trans_le h.width) hD
    have hMem := mem_digitCover h R (hl ▸ hi) (high_digits_low_of_zero_supply h.prime hZero)
    exact mem_filter.mpr ⟨htRange,hMem⟩
  have hResult := count_residue_cover hPeriod hSub
    ((digitCover_card h b R).trans (Nat.mul_le_mul_left _ (card_lowDigits_le p ((p+1)/2) b)))
  simpa only [Nat.mul_assoc, show (4:ℕ) = 2*2 by decide,Nat.mul_left_comm] using hResult

theorem simple_failure_geometric {A B C W N p r : ℕ} (h : GoodPrime A B C W p)
    (hp3 : 3 ≤ p) (hPeriod : p^(2*r+1) ≤ N) :
    (simpleFailures A B C W N p).card * p * 2^r ≤ 4*N*W := by
  let H := (p+1)/2
  have hH : 3*H ≤ 2*p := by dsimp [H]; omega
  have hSq : 2*H^2 ≤ p^2 := by
    have hz := Nat.mul_le_mul hH hH
    nlinarith only [hz, Nat.zero_le (H^2)]
  have hPow : 2^r * H^(2*r) ≤ p^(2*r) := calc
    _ = (2*H^2)^r := by rw [mul_pow, pow_mul]
    _ ≤ (p^2)^r := Nat.pow_le_pow_left hSq _
    _ = _ := (pow_mul _ _ _).symm
  have hRaw := simple_failure_period_bound h hPeriod
  refine Nat.le_of_mul_le_mul_left (c := p^(2*r)) ?_ (pow_pos h.prime.pos _)
  calc
    _ = 2^r * ((simpleFailures A B C W N p).card * p^(2*r+1)) := by rw [pow_succ]; ring
    _ ≤ 2^r * (4*N*W*H^(2*r)) := Nat.mul_le_mul_left _ hRaw
    _ = (2^r*H^(2*r))*(4*N*W) := by ring
    _ ≤ p^(2*r)*(4*N*W) := Nat.mul_le_mul_right _ hPow

private theorem window_factorization_unique {n W p i : ℕ} (hW : W ≤ n) (hP : W ≤ p)
    (hi : i < W) (hR : n%p = i) :
    (n.descFactorial W).factorization p = (n-i).factorization p := by
  have hNz (j) (hj : j ∈ range W) : n-j ≠ 0 := (Nat.sub_pos_of_lt ((mem_range.mp hj).trans_le hW)).ne'
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod hNz, Finsupp.finsetSum_apply]
  apply sum_eq_single_of_mem i (mem_range.mpr hi)
  intro j hj hne
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  have hjW := mem_range.mp hj
  exact hne ((offset_eq_remainder (hjW.trans_le hW).le (hjW.trans_le hP) hd).symm.trans hR)

def squareDemands (A B C W N p : ℕ) : Finset ℕ :=
  (range N).filter fun t =>
    let n := quadratic A B C t
    W ≤ n ∧ 2 ≤ (n.descFactorial W).factorization p

theorem square_demand_period_bound {A B C W N p : ℕ} (h : GoodPrime A B C W p)
    (hPeriod : p^2 ≤ N) :
    (squareDemands A B C W N p).card * p^2 ≤ 4*N*W := by
  let R : Finset ℕ := {0}
  let F := digitCover A B C W p 1 R
  have hSub : squareDemands A B C W N p ⊆ (range N).filter fun t => t % p^2 ∈ F := by
    intro t ht
    obtain ⟨htRange,hW,hBig⟩ := mem_filter.mp ht
    let n := quadratic A B C t
    have hPos : (n.descFactorial W).factorization p ≠ 0 :=
      ((by decide : 0 < 2).trans_le hBig).ne'
    obtain ⟨i,hi,hD⟩ := prime_divides_offset h.prime W (Nat.dvd_of_factorization_pos hPos)
    have hLow : n%p = i := offset_eq_remainder (hi.trans_le hW).le (hi.trans_le h.width) hD
    have hVal : 2 ≤ (n-i).factorization p :=
      (window_factorization_unique hW h.width hi hLow) ▸ hBig
    have hSq := (h.prime.pow_dvd_iff_le_factorization
      (Nat.sub_pos_of_lt (hi.trans_le hW)).ne').mpr hVal
    have hTerm : n-i = p*(n/p) := by
      have hh := Nat.div_add_mod n p
      rw [hLow] at hh
      omega
    rw [hTerm,pow_two] at hSq
    have hDiv := Nat.dvd_of_mul_dvd_mul_left h.prime.pos hSq
    have hHigh : n/p % p^1 ∈ R := by
      simp only [R,pow_one,mem_singleton,Nat.mod_eq_zero_of_dvd hDiv]
    have hMem := mem_digitCover h R (hLow ▸ hi) hHigh
    exact mem_filter.mpr ⟨htRange,hMem⟩
  have hh := count_residue_cover hPeriod hSub (digitCover_card h 1 R)
  simpa only [R,card_singleton,Nat.mul_one,Nat.mul_assoc,
    show (4:ℕ)=2*2 by decide,Nat.mul_left_comm] using hh

#print axioms simple_failure_geometric
#print axioms square_demand_period_bound

end Erdos396QuadraticTails
