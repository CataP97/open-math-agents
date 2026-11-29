import RegisteredBudget
import Mathlib.Tactic.Positivity

/-! A fixed digit alphabet preserves a sufficient norm-layer budget at all larger depths. -/

namespace Erdos142DigitNorm

open Finset

def digitProduct (b : ℕ) (S : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | d + 1 => (S ×ˢ digitProduct b S d).image (fun p => p.1 + b * p.2)

def endpoint (b D : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => D + b * endpoint b D d

private theorem digit_rem {b x q : ℕ} (hx : x < b) : (x + b*q) % b = x := by
  simp [Nat.add_mod, Nat.mod_eq_of_lt hx]

private theorem digit_quot {b x q : ℕ} (hx : x < b) : (x + b*q) / b = q := by
  rw [Nat.add_mul_div_left x q (by omega), Nat.div_eq_of_lt hx, zero_add]

theorem digit_product_card {b : ℕ} {S : Finset ℕ} (small : ∀ x ∈ S, x < b) (d : ℕ) :
    (digitProduct b S d).card = S.card^d := by
  induction d with
  | zero => simp [digitProduct]
  | succ d ih =>
    rw [digitProduct, card_image_of_injOn, card_product, ih, pow_succ']
    intro x hx y hy same
    have hx1 := small x.1 (mem_product.mp hx).1
    have hy1 := small y.1 (mem_product.mp hy).1
    have hrem := congrArg (fun n : ℕ => n % b) same
    have hquot := congrArg (fun n : ℕ => n / b) same
    exact Prod.ext
      (by simpa only [digit_rem hx1, digit_rem hy1] using hrem)
      (by simpa only [digit_quot hx1, digit_quot hy1] using hquot)

theorem digit_product_bounds {b D : ℕ} {S : Finset ℕ} (hDb : D < b)
    (digits : ∀ x ∈ S, x ≤ D) {d x : ℕ} (hx : x ∈ digitProduct b S d) :
    boundedDigits b D d x ∧ x ≤ endpoint b D d := by
  induction d generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa [digitProduct] using hx
    simp [boundedDigits, endpoint, hx0]
  | succ d ih =>
    rw [digitProduct] at hx
    obtain ⟨⟨digit, q⟩, inprod, rfl⟩ := mem_image.mp hx
    obtain ⟨hd, hq⟩ := mem_product.mp inprod
    have d_le := digits digit hd
    have d_lt := d_le.trans_lt hDb
    obtain ⟨bounded, upper⟩ := ih hq
    exact ⟨by simpa only [boundedDigits, digit_rem d_lt, digit_quot d_lt] using And.intro d_le bounded,
      Nat.add_le_add d_le (Nat.mul_le_mul_left _ upper)⟩

theorem tensor_budget_step {a b D W d L : ℕ} (positive : 0 < d) (growth : 4*a ≤ b)
    (budget : (d*D^2+1)^2 * a^d ≤ L * endpoint b W d) :
    ((d+1)*D^2+1)^2 * a^(d+1) ≤ L * endpoint b W (d+1) := by
  have slope : (d+1)*D^2+1 ≤ 2*(d*D^2+1) := by
    have mono := Nat.mul_le_mul_right (D^2) (show 1 ≤ d by omega)
    simp only [one_mul] at mono
    rw [Nat.add_mul, one_mul]
    omega
  calc
    _ ≤ (2*(d*D^2+1))^2 * a^(d+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left slope 2)
    _ = (4*a)*((d*D^2+1)^2 * a^d) := by rw [Nat.pow_succ a]; ring
    _ ≤ b*(L * endpoint b W d) := Nat.mul_le_mul growth budget
    _ = L * (b * endpoint b W d) := by ring
    _ ≤ L * endpoint b W (d+1) := by
      rw [endpoint]
      exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

theorem tensor_budget {a b D W d cutoff L : ℕ} (positive : 0 < cutoff)
    (growth : 4*a ≤ b) (cut : cutoff ≤ d)
    (first : (cutoff * D^2 + 1)^2 * a^cutoff ≤ L * endpoint b W cutoff) :
    (d * D^2 + 1)^2 * a^d ≤ L * endpoint b W d := by
  induction d, cut using Nat.le_induction with
  | base => exact first
  | succ j hj ih => exact tensor_budget_step (positive.trans_le hj) growth ih

/-- The digit alphabet in Pixelstorm44's note 303989 on the triadic step. -/
def sampleDigits : Finset ℕ :=
  {1, 2, 7, 11, 13, 14, 15, 30, 32, 33, 36, 37, 41, 43, 44, 47,
   52, 59, 65, 72, 75, 78, 87, 89, 90, 95, 100, 102, 103, 104, 110, 112,
   115, 118, 122, 133, 136, 137, 138, 142, 145, 150, 153, 158, 159, 160, 167, 170,
   171, 173, 177, 183, 186, 190, 191, 192, 196, 200}

theorem sample_product_budget {d : ℕ} (cut : 15 ≤ d) :
    let A := digitProduct 401 sampleDigits d
    A.Nonempty ∧ (∀ x ∈ A, boundedDigits 401 200 d x) ∧
      (d * 200^2 + 1)^2 * A.card ≤ endpoint 401 200 d := by
  have digits : ∀ x ∈ sampleDigits, x ≤ 200 := by decide +kernel
  have count : sampleDigits.card = 58 := by decide +kernel
  have product_count := digit_product_card (fun x hx => (digits x hx).trans_lt (by decide : 200 < 401)) d
  rw [count] at product_count
  refine ⟨card_pos.mp (by rw [product_count]; positivity), fun x hx => ?_, ?_⟩
  · exact (digit_product_bounds (by decide : 200 < 401) digits hx).1
  · rw [product_count]
    simpa only [one_mul] using
      (tensor_budget (a := 58) (b := 401) (D := 200) (W := 200) (L := 1)
        (by decide) (by decide) cut (by decide +kernel))

def sampleIntervalTensor (d : ℕ) : Finset ℕ :=
  let lower := sampleDigits.image (fun x => x-1)
  (digitProduct 401 lower d).image (fun x => x+1)

private theorem bound_digits_mono {b C D d x : ℕ} (he : C ≤ D)
    (h : boundedDigits b C d x) : boundedDigits b D d x := by
  induction d generalizing x with
  | zero => exact h
  | succ d ih =>
    exact ⟨h.1.trans he, ih h.2⟩

theorem sample_interval_budget {d : ℕ} (cut : 15 ≤ d) :
    let A := sampleIntervalTensor d
    let N := 1 + endpoint 401 199 d
    A.Nonempty ∧ (∀ x ∈ A, x ∈ Icc 1 N ∧ boundedDigits 401 200 d x) ∧
      (d*200^2+1)^2 * A.card ≤ N := by
  let lower := sampleDigits.image (fun x => x-1)
  have size : lower.card = 58 := by decide +kernel
  have all : ∀ x ∈ lower, x ≤ 199 := by decide +kernel
  have count : (sampleIntervalTensor d).card = 58^d := by
    unfold sampleIntervalTensor
    change ((digitProduct 401 lower d).image (fun x => x+1)).card = 58^d
    rw [card_image_of_injOn,
      digit_product_card (fun x hx => (all x hx).trans_lt (by decide : 199 < 401)), size]
    intro x _ y _ h
    exact Nat.add_right_cancel h
  refine ⟨card_pos.mp (by rw [count]; positivity), ?_, ?_⟩
  · intro x hx
    change x ∈ (digitProduct 401 lower d).image (fun x => x+1) at hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨digits, size_bound⟩ := digit_product_bounds (by decide : 199 < 401) all hu
    refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    cases d with
    | zero => omega
    | succ d =>
      change u % 401 ≤ 199 ∧ boundedDigits 401 199 d (u/401) at digits
      change (u+1) % 401 ≤ 200 ∧ boundedDigits 401 200 d ((u+1)/401)
      have low : u % 401 + 1 < 401 := by omega
      have split : u+1 = (u%401 + 1) + 401*(u/401) := by
        have h := Nat.mod_add_div u 401
        omega
      have rem : (u+1) % 401 = u%401 + 1 := by
        rw [split]
        exact digit_rem low
      have quot : (u+1) / 401 = u/401 := by
        calc
          (u+1) / 401 = ((u%401+1) + 401*(u/401)) / 401 := congrArg (· / 401) split
          _ = u/401 := digit_quot low
      rw [rem, quot]
      exact ⟨by omega, bound_digits_mono (by decide) digits.2⟩
  · rw [count]
    have h := tensor_budget (a := 58) (b := 401) (D := 200) (W := 199) (L := 1)
      (by decide) (by decide) cut (by decide +kernel)
    simp only [one_mul] at h
    exact h.trans (by omega)

#print axioms Erdos142DigitNorm.digit_product_card
#print axioms Erdos142DigitNorm.digit_product_bounds
#print axioms Erdos142DigitNorm.tensor_budget
#print axioms Erdos142DigitNorm.sample_product_budget
#print axioms Erdos142DigitNorm.sample_interval_budget

end Erdos142DigitNorm
