import MarkedSampling

open scoped BigOperators

noncomputable section

namespace Erdos101.MarkedSampling

/-- The lower line through the first and second powers of 11/23 is below all
nonnegative integer powers. These powers give the probability of clearing a gap. -/
theorem gap_probability (h : ℕ) :
    (11 / 23 : ℝ) * (35 / 23 - 12 / 23 * h) ≤ (11 / 23 : ℝ) ^ h := by
  by_cases H : h ≤ 2
  · interval_cases h <;> norm_num
  · have H' : (3 : ℝ) ≤ h := by exact_mod_cast (show 3 ≤ h by omega)
    have lower : 0 ≤ (11 / 23 : ℝ) ^ h := pow_nonneg (by norm_num) _
    linarith only [H', lower]

/-- An s-face has at most s(s-3)/2 diagonals. If each vertex lies on at most
two eligible diagonals, this improves to s. Together they give the uniform
cost per unit of excess over a triangle. -/
theorem diagonal_count {s d : ℝ} (hsize : s = 4 ∨ 5 ≤ s)
    (hdiag : d ≤ s * (s - 3) / 2) (hvertex : d ≤ s) :
    d ≤ 5 / 2 * (s - 3) := by
  rcases hsize with rfl | large
  · linarith only [hdiag]
  · linarith only [large, hvertex]

/-- The correction to the Melchior moment at retention 12/23. The inputs
are the gap-clearing lower bound and the diagonal double count. -/
theorem face_defect_moment {R B O u edges defect : ℝ}
    (lower : (12 / 23 : ℝ) * (11 / 23) * (35 / 23 * (R - u - B) - 12 / 23 * (2 * O)) ≤ edges)
    (upper : edges ≤ (5 / 2 : ℝ) * (12 / 11) * defect) :
    8470 / 60835 * (R - B - u) - 5808 / 60835 * O ≤ defect := by
  linarith only [lower, upper]

/-- Line score accounting for the positional correction. The class (2,0)
contributes to O. Other classes contribute positive robust incidences if
they have at least two marks, and negative blocked incidences otherwise. -/
def faceScore (k i : ℕ) : ℝ :=
  if k = 2 ∧ i = 0 then -(5808 / 60835)
  else if i < 2 then -(8470 / 60835) * (↑(k - i) : ℝ)
  else (8470 / 60835) * (↑(k - i) : ℝ)

def correctedWeight (k i : ℕ) : ℝ :=
  sampleWeight (12 / 23) k i - faceScore k i

theorem corrected_class_inequality {k i : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 4) (hi : i ≤ k) :
    447539 * markedCount k i + 182505 * correctedWeight k i ≤
      286699 * (i.choose 2 : ℝ) + 120630 * (i * (k - i) : ℕ) +
        67104 * ((k - i).choose 2 : ℝ) := by
  interval_cases k <;> interval_cases i <;>
    norm_num [markedCount, correctedWeight, faceScore, sampleWeight, keepProbability, Nat.choose]

theorem corrected_table_bound {L : Finset (ℕ × ℕ)}
    (valid : ∀ x ∈ L, 2 ≤ x.1 ∧ x.1 ≤ 4 ∧ x.2 ≤ x.1)
    {a : ℕ × ℕ → ℝ} (nonneg : ∀ x ∈ L, 0 ≤ a x)
    {M X U u : ℝ}
    (mm : (∑ x ∈ L, a x * (x.2.choose 2 : ℝ)) = M)
    (mu : (∑ x ∈ L, a x * (x.2 * (x.1 - x.2) : ℕ)) = X)
    (uu : (∑ x ∈ L, a x * ((x.1 - x.2).choose 2 : ℝ)) = U)
    (moment : 3 - (8470 / 60835) * u ≤ ∑ x ∈ L, a x * correctedWeight x.1 x.2) :
    447539 * (∑ x ∈ L, a x * markedCount x.1 x.2) + 547515 - 25410 * u ≤
      286699 * M + 120630 * X + 67104 * U := by
  have bound := sum_class_certificate (D := 447539) (scale := 182505) (w := correctedWeight)
      (α := 286699) (β := 120630) (γ := 67104) (by norm_num) nonneg
      (fun x hx => by
        obtain ⟨lo, hi, hcount⟩ := valid x hx
        exact corrected_class_inequality lo hi hcount)
      mm mu uu moment
  linarith only [bound]

theorem cutoff_495_percent {m u I : ℝ} (hm : 0 < m) (hu : 0 ≤ u)
    (dense : 200 * m ≥ 99 * (m + u))
    (bound : 447539 * I + 547515 - 25410 * u ≤
      286699 / 2 * (m ^ 2 - m) + 120630 * m * u + 33552 * (u ^ 2 - u)) :
    I < (3333 / 10000) * (m + u) * m := by
  have factor : 0 ≤ (101 * m - 99 * u) * (2279043 * m + 13420800 * u) :=
    mul_nonneg (by linarith only [dense]) (by linarith only [hm, hu])
  have budget : 19800 * (286699 * m ^ 2 + 241260 * m * u + 67104 * u ^ 2) ≤
      5906823543 * (m + u) * m := by nlinarith only [factor]
  have rounded : 5906823543 * (m + u) * m ≤
      (3333 / 10000) * 17722544400 * (m + u) * m := by
    nlinarith only [mul_nonneg (show 0 ≤ m + u by linarith only [hm, hu]) hm.le]
  nlinarith only [bound, budget, rounded, hm, hu]

#print axioms gap_probability
#print axioms diagonal_count
#print axioms face_defect_moment
#print axioms corrected_class_inequality
#print axioms corrected_table_bound
#print axioms cutoff_495_percent

end Erdos101.MarkedSampling
