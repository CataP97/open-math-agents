import Erdos396ModeratePrimeTails

/-! The dyadic prime-tail sum for any family with a geometric residue bound. -/

namespace Erdos396ModeratePrimeTails

open Finset

def screenedPrimes (N T d : ℕ) : Finset ℕ :=
  (range (N+1)).filter fun p => p.Prime ∧ T < p ∧ p^d ≤ N

def screenedPrimeTail (N T d : ℕ) (F : ℕ → Finset ℕ) : Finset ℕ :=
  (screenedPrimes N T d).biUnion F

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

private theorem scaled_square_linear_le_pow (r k : ℕ) :
    (2*r+3)^2*2^k ≤ (13*2^(max r k))*(2*k+1)^2 := by
  let q := max r k-k
  have hR : r ≤ max r k := le_max_left _ _
  have hK : k ≤ max r k := le_max_right _ _
  have hQ : q+k = max r k := by dsimp [q]; omega
  have hBound : 2*r+3 ≤ (2*q+3)*(2*k+1) := calc
    _ ≤ 2*(q+k)+3 := by omega
    _ ≤ _ := by nlinarith only [Nat.zero_le k,Nat.zero_le (q*k)]
  calc
    _ ≤ ((2*q+3)*(2*k+1))^2*2^k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hBound 2)
    _ = ((2*q+3)^2*2^k)*(2*k+1)^2 := by rw [mul_pow]; ring
    _ ≤ ((13*2^q)*2^k)*(2*k+1)^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (square_linear_le_pow q))
    _ = _ := by rw [mul_assoc 13,← pow_add,hQ]

private theorem geometric_dyadic_point (F : ℕ → Finset ℕ) {p N w d j k : ℕ}
    (hF : ∀ r, p^(2*r+1) ≤ N → (F p).card*p*2^r ≤ 2*N*w)
    (hN : N ≠ 0) (hd : 2 ≤ d) (hk : 2*k+1 ≤ d) (hj : 0 < j)
    (hp : p ∈ dyadicPrimes j) (hCut : p^d ≤ N) :
    (F p).card * p * ((Nat.log 2 N)^2*2^k) ≤ 26*N*w*(2*k+1)^2*(j+1)^2 := by
  let b := Nat.log 2 N
  let m := b/(j+1)
  let r := (m-1)/2
  have hBand := mem_Ioc.mp (mem_filter.mp hp).1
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
  have hPeriodMax : p^(2*(max r k)+1) ≤ N := by
    rcases le_total r k with h | h
    · rw [max_eq_right h]
      exact (Nat.pow_le_pow_right (mem_filter.mp hp).2.pos hk).trans hCut
    · rwa [max_eq_left h]
  have hCount := hF (max r k) hPeriodMax
  have hbnd : b < (m+1)*(j+1) := calc
    b = (j+1)*m + b%(j+1) := (Nat.div_add_mod b (j+1)).symm
    _ < (j+1)*m + (j+1) := Nat.add_lt_add_left (Nat.mod_lt _ (Nat.succ_pos j)) _
    _ = _ := by ring
  have hBSq : b^2*2^k ≤ ((13*2^(max r k))*(2*k+1)^2)*(j+1)^2 := calc
    _ ≤ ((m+1)*(j+1))^2*2^k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbnd.le _)
    _ ≤ ((2*r+3)*(j+1))^2*2^k :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hHi) _)
    _ = ((2*r+3)^2*2^k)*(j+1)^2 := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (scaled_square_linear_le_pow r k)
  calc
    _ ≤ ((F p).card*p)*(((13*2^(max r k))*(2*k+1)^2)*(j+1)^2) :=
      Nat.mul_le_mul_left _ hBSq
    _ = ((F p).card*p*2^(max r k))*(13*(2*k+1)^2*(j+1)^2) := by ring
    _ ≤ (2*N*w)*(13*(2*k+1)^2*(j+1)^2) := Nat.mul_le_mul_right _ hCount
    _ = _ := by ring

private noncomputable def activePrimes (N T d j : ℕ) : Finset ℕ := by
  classical
  exact (dyadicPrimes j).filter fun p => T < p ∧ p^d ≤ N

private noncomputable def bandCount (F : ℕ → Finset ℕ) (N T d j : ℕ) : ℕ :=
  ∑ p ∈ activePrimes N T d j, (F p).card

private theorem geometric_dyadic_band (F : ℕ → Finset ℕ) {N w T d j k : ℕ}
    (hF : ∀ p, p.Prime → 3 ≤ p → T < p → ∀ r,
      p^(2*r+1) ≤ N → (F p).card*p*2^r ≤ 2*N*w) (hN : N ≠ 0)
    (hd : 2 ≤ d) (hk : 2*k+1 ≤ d) (hj : 0 < j) (hT : 2 ≤ T) :
    ((Nat.log 2 N)^2*2^k) * bandCount F N T d j ≤ 208*N*w*(2*k+1)^2*j := by
  classical
  let s := activePrimes N T d j
  let b := (Nat.log 2 N)^2*2^k
  let c := bandCount F N T d j
  let R := 26*N*w*(2*k+1)^2*(j+1)^2
  have hCard : j*s.card ≤ 2^(j+1) := by
    apply le_trans (Nat.mul_le_mul_left j ?_) (prime_count_dyadic j)
    exact card_filter_le _ _
  have hEach (p : ℕ) (hp : p ∈ s) :
      2^j * (b * (F p).card) ≤ R := by
    obtain ⟨hBand, hpT, hPd⟩ := mem_filter.mp hp
    have hLower := (mem_Ioc.mp (mem_filter.mp hBand).1).1
    calc
      _ ≤ p * (b * (F p).card) := Nat.mul_le_mul_right _ hLower.le
      _ = (F p).card * p * b := by ring
      _ ≤ R := geometric_dyadic_point F (hF p (mem_filter.mp hBand).2 (by omega) hpT) hN hd hk hj hBand hPd
  have hSum : 2^j * (b*c) ≤ s.card*R := calc
    _ = ∑ p ∈ s, 2^j*(b*(F p).card) := by
      dsimp [c, bandCount, s]
      rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ ∑ _p ∈ s, R := sum_le_sum hEach
    _ = _ := by simp
  have hJBound : j*(b*c) ≤ 2*R := by
    refine Nat.le_of_mul_le_mul_left (c := 2^j) ?_ (by positivity)
    calc
      _ = j*(2^j*(b*c)) := by ring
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
    _ = (52*N*w*(2*k+1)^2)*(j+1)^2 := by dsimp [R]; ring
    _ ≤ (52*N*w*(2*k+1)^2)*(4*j^2) := Nat.mul_le_mul_left _ hJSq
    _ = _ := by ring


/-- Retain a factor of `2^k` from the prime cutoff before summing
the remaining digit decay over dyadic prime bands. -/
theorem geometric_prime_tail_weighted (family : ℕ → Finset ℕ) {N w T d k : ℕ}
    (hEach : ∀ p, p.Prime → 3 ≤ p → T < p → ∀ r,
      p^(2*r+1) ≤ N → (family p).card*p*2^r ≤ 2*N*w) (hN : 2 ≤ N) (hd : 2 ≤ d)
    (hT : 2 ≤ T) (hk : 2*k+1 ≤ d) :
    d^2 * (2^k * (screenedPrimeTail N T d family).card) ≤ 208*N*w*(2*k+1)^2 := by
  classical
  let b := Nat.log 2 N
  let B := Icc 1 (b/d)
  let Q := b^2*2^k
  let F := screenedPrimeTail N T d family
  let U (j : ℕ) := (activePrimes N T d j).biUnion family
  have hCover : F ⊆ B.biUnion U := by
    intro n hn
    obtain ⟨p,hpScreen,hMember⟩ := mem_biUnion.mp hn
    obtain ⟨_,hp,hpT,hpD⟩ := mem_filter.mp hpScreen
    let j := Nat.log 2 (p-1)
    have hp3 : 3 ≤ p := by omega
    have hj : 1 ≤ j := (Nat.le_log_iff_pow_le (by decide : 1 < (2 : ℕ)) (by omega)).mpr
      (by simp; omega)
    have hMem : p ∈ dyadicPrimes j := dyadic_index_mem hp hp3
    have hjd : j ≤ b/d := dyadic_index_bound (by omega) (by omega) hMem hpD
    exact mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj,hjd⟩, mem_biUnion.mpr
      ⟨p, mem_filter.mpr ⟨hMem,hpT,hpD⟩, hMember⟩⟩
  have hCard : B.card = b/d := by simp [B, Nat.card_Icc]
  have hBound : Q * F.card ≤ (208*N*w*(2*k+1)^2)*(b/d)^2 := calc
    _ ≤ Q*(B.biUnion U).card := Nat.mul_le_mul_left _ (card_le_card hCover)
    _ ≤ Q * ∑ j ∈ B, (U j).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ j ∈ B, Q*(U j).card := Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ B, Q*bandCount family N T d j := by
      apply sum_le_sum
      intro j _
      exact Nat.mul_le_mul_left _ card_biUnion_le
    _ ≤ ∑ j ∈ B, 208*N*w*(2*k+1)^2*j := by
      apply sum_le_sum
      intro j hj
      exact geometric_dyadic_band family hEach (by omega) hd hk (mem_Icc.mp hj).1 hT
    _ ≤ ∑ _j ∈ B, 208*N*w*(2*k+1)^2*(b/d) := by
      apply sum_le_sum
      intro j hj
      exact Nat.mul_le_mul_left _ (mem_Icc.mp hj).2
    _ = _ := by simp [hCard, pow_two]; ring
  have hB : 0 < b := (Nat.le_log_iff_pow_le (by decide : 1 < (2 : ℕ)) (by omega)).mpr (by simpa using hN)
  have hDiv := Nat.pow_le_pow_left (Nat.div_mul_le_self b d) 2
  rw [mul_pow] at hDiv
  refine Nat.le_of_mul_le_mul_left (c := b^2) ?_ (pow_pos hB _)
  calc
    _ = d^2*(Q*F.card) := by dsimp only [Q]; ring
    _ ≤ d^2*((208*N*w*(2*k+1)^2)*(b/d)^2) := Nat.mul_le_mul_left _ hBound
    _ = ((b/d)^2*d^2)*(208*N*w*(2*k+1)^2) := by ring
    _ ≤ b^2*(208*N*w*(2*k+1)^2) := Nat.mul_le_mul_right _ hDiv

theorem geometric_prime_tail (family : ℕ → Finset ℕ) {N w T d : ℕ}
    (hEach : ∀ p, p.Prime → 3 ≤ p → T < p → ∀ r,
      p^(2*r+1) ≤ N → (family p).card*p*2^r ≤ 2*N*w) (hN : 2 ≤ N) (hd : 2 ≤ d)
    (hT : 2 ≤ T) :
    d^2 * (screenedPrimeTail N T d family).card ≤ 208*N*w := by
  simpa using geometric_prime_tail_weighted (k := 0) family hEach hN hd hT (by omega)

#print axioms geometric_prime_tail_weighted
#print axioms geometric_prime_tail

end Erdos396ModeratePrimeTails
