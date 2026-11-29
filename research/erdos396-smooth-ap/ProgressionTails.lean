import GeometricPrimeTails

/-! Moderate-prime digit failures on a progression with smooth modulus. -/

namespace Erdos396SmoothAP

open Finset
open scoped Classical
open Erdos396ModeratePrimeTails
  (digit lowDigits mem_lowDigits card_lowDigits_le digit_mod_pow offset_eq_remainder
   screenedPrimeTail screenedPrimes geometric_prime_tail geometric_prime_tail_weighted)

def endpoint (M t : ℕ) : ℕ := M*(t+1)-1

def highDigit (p n : ℕ) : Prop := ∃ r : ℕ, p ≤ 2*digit n p r

noncomputable def primeFailures (M w T p : ℕ) : Finset ℕ := by
  classical
  exact (range T).filter fun t => (∃ i < w, p ∣ endpoint M t-i) ∧ ¬ highDigit p (endpoint M t)

def cutoffWeight (d : ℕ) : ℕ :=
  max (d^2) (2^((d-1)/2))

def residueCover (p w L : ℕ) : Finset ℕ :=
  (range w ×ˢ lowDigits p ((p+1)/2) L).image (fun x => p*x.2+x.1)

theorem residue_cover_card (p w L : ℕ) :
    (residueCover p w L).card ≤ w*((p+1)/2)^L := by
  apply card_image_le.trans
  rw [card_product, card_range]
  exact Nat.mul_le_mul_left _ (card_lowDigits_le _ _ _)

private theorem endpoint_reflects_modEq {M P a b : ℕ} (hM : 0 < M)
    (hCop : P.Coprime M)
    (h : endpoint M a ≡ endpoint M b [MOD P]) : a ≡ b [MOD P] := by
  have hA : 1 ≤ M*(a+1) := Nat.mul_pos hM (Nat.succ_pos _)
  have hB : 1 ≤ M*(b+1) := Nat.mul_pos hM (Nat.succ_pos _)
  have hAdd : M*(a+1) ≡ M*(b+1) [MOD P] := by
    simpa only [endpoint, Nat.sub_add_cancel hA, Nat.sub_add_cancel hB] using h.add_right 1
  exact Nat.ModEq.add_right_cancel' 1 (Nat.ModEq.cancel_left_of_coprime hCop hAdd)

/-- Composing the remainder map with the invertible endpoint affine map
preserves the cap per period. -/
theorem count_progression_residues {M P T : ℕ} (hM : 0 < M) (hCop : P.Coprime M)
    (R : Finset ℕ) :
    ((range T).filter (fun t => endpoint M t % P ∈ R)).card ≤ (T/P+1)*R.card := by
  have hProduct : (range (T/P+1) ×ˢ R).card = (T/P+1)*R.card := by simp
  rw [← hProduct]
  apply card_le_card_of_injOn (fun t : ℕ => (t/P, endpoint M t % P))
  · intro t ht
    obtain ⟨ht, hR⟩ := mem_filter.mp ht
    have hq := Nat.div_le_div_right (c := P) (mem_range.mp ht).le
    refine mem_product.mpr ⟨mem_range.mpr ?_, hR⟩
    change t/P < T/P+1
    omega
  · intro a _ b _ hab
    exact Nat.ext_div_modEq (congrArg Prod.fst hab)
      (endpoint_reflects_modEq hM hCop (congrArg Prod.snd hab))

theorem failure_mem_residue_cover {p M w T t L : ℕ} (hp : p.Prime)
    (hM : w < M) (hpw : w ≤ p) (ht : t ∈ primeFailures M w T p) :
    endpoint M t % p^(L+1) ∈ residueCover p w L := by
  obtain ⟨_, ⟨i, hi, hDvd⟩, hSupply⟩ := mem_filter.mp ht
  let n := endpoint M t
  have hMle : M ≤ M*(t+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hN : w ≤ n := by dsimp [n, endpoint]; omega
  have hRem := offset_eq_remainder (hi.le.trans hN) (hi.trans_le hpw) hDvd
  let x := n % p^(L+1)
  let y := x/p
  have hy : y = n/p % p^L := by
    dsimp [y, x]
    rw [pow_succ', Nat.mod_mul_right_div_self]
  have hx : x%p = n%p :=
    Nat.mod_mod_of_dvd _ (dvd_pow_self _ (Nat.succ_ne_zero _))
  have hLow (j : ℕ) (hj : j < L) : digit y p j < (p+1)/2 := by
    rw [hy, digit_mod_pow hj]
    have hSmall : digit n p (j+1) < (p+1)/2 := by
      by_contra! hLarge
      apply hSupply
      have hTarget : p ≤ 2*digit n p (j+1) := by omega
      exact ⟨j+1, hTarget⟩
    simpa only [digit, Nat.div_div_eq_div_mul, ← pow_succ'] using hSmall
  refine mem_image.mpr ⟨(x%p,y), mem_product.mpr ⟨?_, ?_⟩, Nat.div_add_mod x p⟩
  · rw [mem_range, hx, hRem]
    exact hi
  · apply mem_lowDigits hp.pos (hy ▸ Nat.mod_lt _ (pow_pos hp.pos _)) hLow

theorem progression_period_bound {p M w T L : ℕ} (hp : p.Prime) (hM : w < M)
    (hw : w ≤ p) (hNot : ¬ p ∣ M) (hP : p^(L+1) ≤ T) :
    (primeFailures M w T p).card*p^(L+1) ≤ 2*T*w*((p+1)/2)^L := by
  let P := p^(L+1)
  let R := residueCover p w L
  let F := (range T).filter fun t => endpoint M t % P ∈ R
  have hSub : primeFailures M w T p ⊆ F := fun t ht =>
    mem_filter.mpr ⟨(mem_filter.mp ht).1, failure_mem_residue_cover hp hM hw ht⟩
  have hCop : P.Coprime M := (hp.coprime_iff_not_dvd.mpr hNot).pow_left _
  have hDiv := Nat.div_mul_le_self T P
  have hUpper : (T/P+1)*P ≤ 2*T := by
    rw [add_mul, one_mul]
    change P ≤ T at hP
    omega
  calc
    _ ≤ F.card*P := Nat.mul_le_mul_right _ (card_le_card hSub)
    _ ≤ ((T/P+1)*R.card)*P := Nat.mul_le_mul_right _
      (count_progression_residues (by omega) hCop R)
    _ = ((T/P+1)*P)*R.card := by ring
    _ ≤ (2*T)*R.card := Nat.mul_le_mul_right _ hUpper
    _ ≤ (2*T)*(w*((p+1)/2)^L) := Nat.mul_le_mul_left _ (residue_cover_card _ _ _)
    _ = _ := by ring

theorem progression_geometric {p M w T r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hM : w < M) (hw : w ≤ p) (hNot : ¬ p ∣ M) (hP : p^(2*r+1) ≤ T) :
    (primeFailures M w T p).card*p*2^r ≤ 2*T*w := by
  let H := (p+1)/2
  have hH : 3*H ≤ 2*p := by dsimp [H]; omega
  have hSq : 2*H^2 ≤ p^2 := by
    have hz := Nat.mul_le_mul hH hH
    nlinarith only [hz, Nat.zero_le (H^2)]
  have hPow : 2^r*H^(2*r) ≤ p^(2*r) := calc
    _ = (2*H^2)^r := by rw [mul_pow, pow_mul]
    _ ≤ (p^2)^r := Nat.pow_le_pow_left hSq _
    _ = _ := (pow_mul _ _ _).symm
  have hRaw := progression_period_bound hp hM hw hNot hP
  refine Nat.le_of_mul_le_mul_left (c := p^(2*r)) ?_ (pow_pos hp.pos _)
  calc
    _ = 2^r*((primeFailures M w T p).card*p^(2*r+1)) := by rw [pow_succ]; ring
    _ ≤ 2^r*(2*T*w*H^(2*r)) := Nat.mul_le_mul_left _ hRaw
    _ = (2^r*H^(2*r))*(2*T*w) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hPow

/-- The bound is independent of the size of the smooth modulus M. -/
theorem uniform_progression_tail {M w T B d : ℕ} (hM : w < M)
    (hSmooth : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B)
    (hB : 2 ≤ B) (hw : w ≤ B) (hT : 2 ≤ T) (hd : 2 ≤ d) :
    cutoffWeight d*(screenedPrimeTail T B d (primeFailures M w T)).card ≤ 208*T*w := by
  let bins := primeFailures M w T
  let F := screenedPrimeTail T B d bins
  have hEach (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hBp : B < p)
      (r : ℕ) (hPower : p^(2*r+1) ≤ T) : (bins p).card*p*2^r ≤ 2*T*w := by
    have hNot : ¬p ∣ M := fun h => (Nat.not_le_of_gt hBp) (hSmooth p hp h)
    exact progression_geometric hp hp3 hM (hw.trans hBp.le) hNot hPower
  let r := (d-1)/2
  have hDepth : 2*r+1 ≤ d := by dsimp [r]; omega
  change max (d^2) (2^r)*F.card ≤ 208*T*w
  rcases le_total (d^2) (2^r) with h | h
  · rw [max_eq_right h]
    apply Nat.le_of_mul_le_mul_left (c := (2*r+1)^2) ?_ (by positivity)
    calc
      _ ≤ d^2*(2^r*F.card) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hDepth _)
      _ ≤ 208*T*w*(2*r+1)^2 := geometric_prime_tail_weighted bins hEach hT hd hB hDepth
      _ = _ := Nat.mul_comm _ _
  · rw [max_eq_left h]
    exact geometric_prime_tail bins hEach hT hd hB

#print axioms count_progression_residues
#print axioms progression_period_bound
#print axioms uniform_progression_tail

end Erdos396SmoothAP
