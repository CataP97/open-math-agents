import Mathlib

open scoped BigOperators

noncomputable section

namespace Erdos101.MarkedSampling

/-- Probability of retaining exactly j points from a k-point line with i marks,
when all marks are retained and each other point is retained with probability p. -/
def keepProbability (p : ℝ) (k i j : ℕ) : ℝ :=
  if i ≤ j ∧ j ≤ k then
    ((k - i).choose (j - i) : ℝ) * p ^ (j - i) * (1 - p) ^ (k - j)
  else 0

def sampleWeight (p : ℝ) (k i : ℕ) : ℝ :=
  keepProbability p k i 2 - keepProbability p k i 4

def markedCount (k i : ℕ) : ℝ :=
  if k = 4 then (i : ℝ) else 0

def denominator (p : ℝ) : ℝ := 3 * p ^ 2 + 14 * p - 3
def mmPrice (p : ℝ) : ℝ := 3 * p ^ 2 + 10 * p - 3
def muPrice (p : ℝ) : ℝ := 3 * p
def uuPrice (p : ℝ) : ℝ := 3 * p ^ 2

theorem class_inequality {p : ℝ} (hp : 2 / 3 ≤ p) (hp' : p ≤ 1)
    {k i : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 4) (hi : i ≤ k) :
    denominator p * markedCount k i + 3 * sampleWeight p k i ≤
      mmPrice p * (i.choose 2 : ℝ) + muPrice p * (i * (k - i) : ℕ) +
        uuPrice p * ((k - i).choose 2 : ℝ) := by
  have p_nonneg : 0 ≤ p := by linarith
  have p_cubed : 0 ≤ p ^ 3 := pow_nonneg p_nonneg _
  have p_squared : 4 / 9 ≤ p ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ p - 2 / 3 by linarith)
      (show 0 ≤ p + 2 / 3 by linarith)]
  have four_unmarked : 0 ≤ 3 * p ^ 3 * (12 - 5 * p) :=
    mul_nonneg (by positivity) (by linarith)
  have one_mark : 0 ≤ (18 : ℝ) * (p - 7 / 18) ^ 2 + 6 * p ^ 2 * (1 - p) := by
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))
  interval_cases k <;> interval_cases i <;>
    norm_num [denominator, mmPrice, muPrice, uuPrice, sampleWeight, keepProbability,
      markedCount, Nat.choose] <;>
    nlinarith

section TableSum

variable {L : Finset (ℕ × ℕ)} {a : ℕ × ℕ → ℝ} {M X U : ℝ}

/-- Lift pointwise certificates to an exact bound on a nonnegative table. -/
theorem sum_class_certificate {D scale α β γ c : ℝ} {w : ℕ → ℕ → ℝ} (scale_nonneg : 0 ≤ scale)
    (nonneg : ∀ x ∈ L, 0 ≤ a x)
    (localBound : ∀ x ∈ L, D * markedCount x.1 x.2 + scale * w x.1 x.2 ≤
      α * (x.2.choose 2 : ℝ) + β * (x.2 * (x.1 - x.2) : ℕ) +
        γ * ((x.1 - x.2).choose 2 : ℝ))
    (mm : (∑ x ∈ L, a x * (x.2.choose 2 : ℝ)) = M)
    (mu : (∑ x ∈ L, a x * (x.2 * (x.1 - x.2) : ℕ)) = X)
    (uu : (∑ x ∈ L, a x * ((x.1 - x.2).choose 2 : ℝ)) = U)
    (moment : c ≤ ∑ x ∈ L, a x * w x.1 x.2) :
    D * (∑ x ∈ L, a x * markedCount x.1 x.2) + scale * c ≤ α * M + β * X + γ * U := by
  calc
    _ ≤ D * (∑ x ∈ L, a x * markedCount x.1 x.2) + scale * (∑ x ∈ L, a x * w x.1 x.2) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left moment scale_nonneg)
    _ = ∑ x ∈ L, a x * (D * markedCount x.1 x.2 + scale * w x.1 x.2) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ∑ x ∈ L, a x *
          (α * (x.2.choose 2 : ℝ) + β * (x.2 * (x.1 - x.2) : ℕ) +
            γ * ((x.1 - x.2).choose 2 : ℝ)) := by
      apply Finset.sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_left (localBound x hx) (nonneg x hx)
    _ = _ := by
      rw [← mm, ← mu, ← uu]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring

/-- Sum the class certificate for any finite nonnegative line-count table. -/
theorem sampling_envelope {p : ℝ} (hp : 2 / 3 ≤ p) (hp' : p ≤ 1)
    (valid : ∀ x ∈ L, 2 ≤ x.1 ∧ x.1 ≤ 4 ∧ x.2 ≤ x.1) (nonneg : ∀ x ∈ L, 0 ≤ a x)
    (mm : (∑ x ∈ L, a x * (x.2.choose 2 : ℝ)) = M)
    (mu : (∑ x ∈ L, a x * (x.2 * (x.1 - x.2) : ℕ)) = X)
    (uu : (∑ x ∈ L, a x * ((x.1 - x.2).choose 2 : ℝ)) = U)
    {c : ℝ} (melchior : c ≤ ∑ x ∈ L, a x * sampleWeight p x.1 x.2) :
    denominator p * (∑ x ∈ L, a x * markedCount x.1 x.2) + 3 * c ≤
      mmPrice p * M + muPrice p * X + uuPrice p * U := by
  refine sum_class_certificate (by norm_num) nonneg ?_ mm mu uu melchior
  intro x hx
  obtain ⟨lo, hi, hcount⟩ := valid x hx
  exact class_inequality hp hp' lo hi hcount

end TableSum

theorem cutoff_52_percent {m u I τ : ℝ} (hm : 0 < m) (hu : 0 ≤ u)
    (dense : 25 * m ≥ 13 * (m + u))
    (incidences : τ * (m + u) * m ≤ I)
    (bound : 23 * I + 27 ≤ 15 / 2 * m ^ 2 + 6 * m * u + 2 * u ^ 2) :
    τ < 4983 / 14950 := by
  have product : 0 ≤ (12 * m - 13 * u) * (9 * m + 100 * u) :=
    mul_nonneg (by linarith) (by linarith)
  have rescaled : 650 * (15 / 2 * m ^ 2 + 6 * m * u + 2 * u ^ 2) ≤
      4983 * (m + u) * m := by nlinarith only [product]
  by_contra! h
  have h' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (show 0 ≤ m + u by linarith)) hm.le
  nlinarith only [bound, incidences, rescaled, h']

/-- Line densities with types (4,2), (4,3), and (2,0), respectively. -/
def twoMarks (x : ℝ) : ℝ := x * (2 - 3 * x) / 6
def threeMarks (x : ℝ) : ℝ := x * (3 * x - 1) / 9
def zeroMarks (x : ℝ) : ℝ := x ^ 2 - 4 * x / 3 + 1 / 2

def thresholdPolynomial (x : ℝ) : ℝ := 99 * x ^ 3 - 192 * x ^ 2 + 125 * x - 27

theorem thresholdPolynomial_strictMono : StrictMono thresholdPolynomial := by
  intro x y hxy
  have slope : 0 < 99 * (x ^ 2 + x * y + y ^ 2) - 192 * (x + y) + 125 := by
    nlinarith only [sq_nonneg (x - y), sq_nonneg (x + y - 128 / 99)]
  calc
    thresholdPolynomial x < thresholdPolynomial x +
        (y - x) * (99 * (x ^ 2 + x * y + y ^ 2) - 192 * (x + y) + 125) :=
      lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hxy) slope)
    _ = thresholdPolynomial y := by unfold thresholdPolynomial; ring

theorem fractional_pair_counts (x : ℝ) :
    twoMarks x + 3 * threeMarks x = x ^ 2 / 2 ∧
    4 * twoMarks x + 3 * threeMarks x = x * (1 - x) ∧
    twoMarks x + zeroMarks x = (1 - x) ^ 2 / 2 ∧
    2 * twoMarks x + 3 * threeMarks x = x / 3 := by
  unfold twoMarks threeMarks zeroMarks
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem fractional_nonnegative {x : ℝ} (hx : 1 / 3 ≤ x) (hx' : x ≤ 2 / 3) :
    0 ≤ twoMarks x ∧ 0 ≤ threeMarks x ∧ 0 < zeroMarks x := by
  refine ⟨div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num),
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num), ?_⟩
  unfold zeroMarks
  nlinarith only [sq_nonneg (x - 2 / 3)]

def bothWeights42 (a b : ℝ) : ℝ :=
  a ^ 2 * (1 - 2 * b) + 4 * a * (1 - a) * b * (1 - b) + (1 - a) ^ 2 * b ^ 2

def bothWeights43 (a b : ℝ) : ℝ :=
  3 * a ^ 2 * (1 - a) * (1 - b) + 3 * a * (1 - a) ^ 2 * b - a ^ 3 * b

theorem discriminant (x : ℝ) :
    4 * twoMarks x * zeroMarks x - (2 * twoMarks x + threeMarks x) ^ 2 =
      -(2 * x / 81) * thresholdPolynomial x := by
  unfold twoMarks threeMarks zeroMarks thresholdPolynomial
  ring

/-- Every two-color retention test passes for the fractional table below the root. -/
theorem fractional_sampling_feasible {x a b : ℝ} (hx : 1 / 3 ≤ x) (hx' : x ≤ 2 / 3)
    (hroot : thresholdPolynomial x ≤ 0)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    0 ≤ twoMarks x * bothWeights42 a b + threeMarks x * bothWeights43 a b +
      zeroMarks x * b ^ 2 := by
  obtain ⟨hA, hB, hC⟩ := fractional_nonnegative hx hx'
  have h42 : a ^ 2 * (1 - 2 * b) ≤ bothWeights42 a b := by
    have h := mul_nonneg (mul_nonneg (mul_nonneg (show 0 ≤ 4 * a by positivity)
      (sub_nonneg.mpr ha')) hb) (sub_nonneg.mpr hb')
    have h' : 0 ≤ (1 - a) ^ 2 * b ^ 2 := by positivity
    unfold bothWeights42
    nlinarith only [h, h']
  have h43 : -(a ^ 2 * b) ≤ bothWeights43 a b := by
    have h1 := mul_nonneg (mul_nonneg (show 0 ≤ 3 * a ^ 2 by positivity)
      (sub_nonneg.mpr ha')) (sub_nonneg.mpr hb')
    have h2 : 0 ≤ 3 * a * (1 - a) ^ 2 * b := by positivity
    have h3 := mul_nonneg (mul_nonneg (sq_nonneg a) (sub_nonneg.mpr ha')) hb
    unfold bothWeights43
    nlinarith only [h1, h2, h3]
  have dd : 0 ≤ 4 * twoMarks x * zeroMarks x - (2 * twoMarks x + threeMarks x) ^ 2 := by
    rw [discriminant]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hroot
  have quad : 0 ≤ twoMarks x - (2 * twoMarks x + threeMarks x) * b + zeroMarks x * b ^ 2 := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4 * zeroMarks x by positivity)
    nlinarith only [dd, sq_nonneg (2 * zeroMarks x * b - (2 * twoMarks x + threeMarks x))]
  let l := twoMarks x - (2 * twoMarks x + threeMarks x) * b
  have lower : a ^ 2 * l + zeroMarks x * b ^ 2 ≤
      twoMarks x * bothWeights42 a b + threeMarks x * bothWeights43 a b + zeroMarks x * b ^ 2 := by
    dsimp [l]
    nlinarith only [mul_le_mul_of_nonneg_left h42 hA, mul_le_mul_of_nonneg_left h43 hB]
  apply le_trans _ lower
  by_cases hl : 0 ≤ l
  · positivity
  · have square_le : a ^ 2 ≤ 1 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha') (show 0 ≤ 1 + a by linarith)]
    have scaled := mul_le_mul_of_nonpos_right square_le (le_of_lt (lt_of_not_ge hl))
    dsimp [l] at scaled ⊢
    linarith only [quad, scaled]

theorem optimal_retention {x : ℝ} (hx : 1 / 2 ≤ x) (hx' : x ≤ 8 / 15) :
    let p := (2 * twoMarks x + threeMarks x) / (2 * zeroMarks x)
    2 / 3 ≤ p ∧ p ≤ 1 := by
  have hC : 0 < zeroMarks x := (fractional_nonnegative (by linarith) (by linarith)).2.2
  have denom : 0 < 2 * zeroMarks x := by positivity
  dsimp
  constructor
  · rw [le_div_iff₀ denom]
    have h := mul_nonneg (show 0 ≤ 2 * x - 1 by linarith) (show 0 ≤ 2 - 3 * x by linarith)
    unfold twoMarks threeMarks zeroMarks at *
    nlinarith only [h]
  · rw [div_le_iff₀ denom]
    unfold twoMarks threeMarks zeroMarks
    nlinarith only [sq_nonneg (x - 29 / 48)]

theorem optimal_weight {x : ℝ} (hx : 1 / 3 ≤ x) (hx' : x ≤ 2 / 3)
    (hroot : 0 ≤ thresholdPolynomial x) :
    let p := (2 * twoMarks x + threeMarks x) / (2 * zeroMarks x)
    twoMarks x * (1 - 2 * p) - threeMarks x * p + zeroMarks x * p ^ 2 ≤ 0 := by
  obtain ⟨_, _, hC⟩ := fractional_nonnegative hx hx'
  have dd : 4 * twoMarks x * zeroMarks x - (2 * twoMarks x + threeMarks x) ^ 2 ≤ 0 := by
    rw [discriminant]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hroot
  let p := (2 * twoMarks x + threeMarks x) / (2 * zeroMarks x)
  have hp : 2 * zeroMarks x * p = 2 * twoMarks x + threeMarks x := by
    dsimp [p]
    field_simp
  change twoMarks x * (1 - 2 * p) - threeMarks x * p + zeroMarks x * p ^ 2 ≤ 0
  apply nonpos_of_mul_nonpos_left _ (show 0 < 4 * zeroMarks x by positivity)
  nlinarith only [dd, congrArg (fun z : ℝ => z ^ 2) hp, congrArg (fun z : ℝ => z * p * (4 * zeroMarks x)) hp]

/-- Comparison of the pair budget to the exact one-third incidence threshold. -/
theorem normalized_budget_at_threshold {x : ℝ} (hx : 1 / 2 ≤ x) (hx' : x ≤ 8 / 15)
    (hroot : 0 ≤ thresholdPolynomial x) :
    let p := (2 * twoMarks x + threeMarks x) / (2 * zeroMarks x)
    mmPrice p * (x ^ 2 / 2) + muPrice p * (x * (1 - x)) +
      uuPrice p * ((1 - x) ^ 2 / 2) ≤ denominator p * (x / 3) := by
  let p := (2 * twoMarks x + threeMarks x) / (2 * zeroMarks x)
  obtain ⟨mm, mu, uu, inc⟩ := fractional_pair_counts x
  have hn := optimal_weight (by linarith : 1 / 3 ≤ x) (by linarith : x ≤ 2 / 3) hroot
  change twoMarks x * (1 - 2 * p) - threeMarks x * p + zeroMarks x * p ^ 2 ≤ 0 at hn
  change mmPrice p * (x ^ 2 / 2) + muPrice p * (x * (1 - x)) +
      uuPrice p * ((1 - x) ^ 2 / 2) ≤ denominator p * (x / 3)
  rw [← mm, ← mu, ← uu, ← inc]
  unfold mmPrice muPrice uuPrice denominator
  nlinarith only [hn]

theorem threshold_bracket :
    thresholdPolynomial (519399 / 1000000) < 0 ∧
      0 < thresholdPolynomial (2597 / 5000) := by
  norm_num [thresholdPolynomial]

/-- The normalized strict conclusion, allowing a positive finite-size Melchior term. -/
theorem strict_normalized_cutoff {x I offset : ℝ} (hx : 1 / 2 ≤ x) (hx' : x ≤ 8 / 15)
    (hroot : 0 ≤ thresholdPolynomial x) (hoffset : 0 < offset)
    (bound : let p := (2 * twoMarks x + threeMarks x) / (2 * zeroMarks x)
      denominator p * I + offset ≤ mmPrice p * (x ^ 2 / 2) + muPrice p * (x * (1 - x)) +
        uuPrice p * ((1 - x) ^ 2 / 2)) :
    I < x / 3 := by
  let p := (2 * twoMarks x + threeMarks x) / (2 * zeroMarks x)
  have hp : 2 / 3 ≤ p := (optimal_retention hx hx').1
  have positive : 0 < denominator p := by
    unfold denominator
    nlinarith only [hp, sq_nonneg p]
  have h := normalized_budget_at_threshold hx hx' hroot
  change mmPrice p * (x ^ 2 / 2) + muPrice p * (x * (1 - x)) +
    uuPrice p * ((1 - x) ^ 2 / 2) ≤ denominator p * (x / 3) at h
  change denominator p * I + offset ≤ _ at bound
  have strict : denominator p * I < denominator p * (x / 3) := by
    linarith only [hoffset, bound, h]
  exact lt_of_mul_lt_mul_left strict positive.le

#print axioms class_inequality
#print axioms sum_class_certificate
#print axioms sampling_envelope
#print axioms cutoff_52_percent
#print axioms thresholdPolynomial_strictMono
#print axioms fractional_pair_counts
#print axioms fractional_sampling_feasible
#print axioms optimal_retention
#print axioms normalized_budget_at_threshold
#print axioms threshold_bracket
#print axioms strict_normalized_cutoff

end Erdos101.MarkedSampling
