import Mathlib

/-! Rational factors used in the path bound and the repeated-kernel error. -/

open scoped BigOperators

namespace Erdos1052KernelBound

theorem sum_add_one_le_prod {ι : Type*} (P : Finset ι) (f : ι → ℚ)
    (nonneg : ∀ p ∈ P, 0 ≤ f p) :
    1 + (∑ p ∈ P, f p) ≤ ∏ p ∈ P, (1 + f p) := by
  classical
  induction P using Finset.induction with
  | empty => simp
  | @insert p Q hp ih =>
    have w : 0 ≤ f p := nonneg p (Finset.mem_insert_self _ _)
    have care (q) (hq : q ∈ Q) : 0 ≤ f q := nonneg q (Finset.mem_insert_of_mem hq)
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    calc
      _ ≤ (1 + f p) * (1 + ∑ q ∈ Q, f q) := by
        nlinarith only [mul_nonneg w (Finset.sum_nonneg care)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih care) (by linarith)

theorem prod_loss {ι : Type*} (P : Finset ι) (f : ι → ℚ)
    (nonneg : ∀ p ∈ P, 0 ≤ f p) :
    (1 - (∑ p ∈ P, f p)) * (∏ p ∈ P, (1 + f p)) ≤ 1 := by
  classical
  induction P using Finset.induction with
  | empty => simp
  | @insert p Q hp ih =>
    have w : 0 ≤ f p := nonneg p (Finset.mem_insert_self _ _)
    have care (q) (hq : q ∈ Q) : 0 ≤ f q := nonneg q (Finset.mem_insert_of_mem hq)
    have step : (1 - (f p + ∑ q ∈ Q, f q)) * (1 + f p) ≤ 1 - ∑ q ∈ Q, f q := by
      nlinarith only [sq_nonneg (f p), mul_nonneg w (Finset.sum_nonneg care)]
    have product_positive : 0 ≤ ∏ q ∈ Q, (1 + f q) :=
      Finset.prod_nonneg fun q hq => by linarith [care q hq]
    rw [Finset.sum_insert hp, Finset.prod_insert hp, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right step product_positive).trans (ih care)

def pathAbundance (path : List ℕ) : ℚ :=
  (path.map (fun p => ((p : ℚ) + 1) / p)).prod

private theorem path_step {p q : ℕ} (hp : 1 < p) (order : 2 * p ≤ q + 1) :
    ((p : ℚ) + 1) / p * (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp1 : 1 < (p : ℚ) := by exact_mod_cast hp
  have hq1 : 1 < (q : ℚ) := by exact_mod_cast (show 1 < q by omega)
  have horder : 2 * (p : ℚ) ≤ (q : ℚ) + 1 := by exact_mod_cast order
  have hle : ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ (p : ℚ) / ((p : ℚ) - 1) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith only [horder]
  calc
    _ ≤ ((p : ℚ) + 1) / p * ((p : ℚ) / ((p : ℚ) - 1)) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by field_simp

/-- The limiting upper factor of any path whose successor is at least
twice the previous vertex minus one. -/
theorem path_cap :
    ∀ tail : List ℕ, ∀ p : ℕ, 1 < p →
      (p :: tail).IsChain (fun a b => 2*a ≤ b+1) →
        pathAbundance (p :: tail) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  intro tail
  induction tail with
  | nil =>
    intro p hp _
    have hp1 : 1 < (p : ℚ) := by exact_mod_cast hp
    have h : ((p : ℚ) + 1) / p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
      div_le_div_of_nonneg_left (show 0 ≤ (p : ℚ)+1 by positivity)
        (show 0 < (p : ℚ)-1 by linarith) (show (p : ℚ)-1 ≤ p by linarith)
    simpa [pathAbundance] using h
  | cons q qs ih =>
    intro p hp h
    obtain ⟨order, tail_chain⟩ := List.isChain_cons_cons.mp h
    have tail_le := ih q (by omega) tail_chain
    calc
      pathAbundance (p :: q :: qs) =
          (((p : ℚ) + 1) / p) * pathAbundance (q :: qs) := by simp [pathAbundance]
      _ ≤ ((p : ℚ) + 1) / p * (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
        mul_le_mul_of_nonneg_left tail_le (by positivity)
      _ ≤ _ := path_step hp order

theorem new_prime_cutoff {A error U r : ℚ} (hU : 1 < U)
    (gap : 0 < 2 - A - 2 * error)
    (loss : 2 * (1 - (2 * r / (U - 1) + 8 / (U+1) + error)) ≤ A) :
    U ≤ 1 + (4*r + 16) / (2 - A - 2 * error) := by
  have m : (8 : ℚ) / (U+1) ≤ 8 / (U-1) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have h : 2 - A - 2 * error ≤ (4*r+16) / (U-1) := by
    have eq : (4*r+16)/(U-1) = 2*(2*r/(U-1)+8/(U-1)) := by ring
    rw [eq]
    linarith only [loss, m]
  have h' := (le_div_iff₀ (show 0 < U-1 by linarith)).mp h
  have h'' : U-1 ≤ (4*r+16)/(2-A-2*error) :=
    (le_div_iff₀ gap).mpr (by simpa only [mul_comm] using h')
  linarith

theorem thin_reciprocal_bound {S : Finset ℕ}
    (size : ∀ z ∈ S, S.card + 3 ≤ z)
    (thin : ∏ z ∈ S, (((z : ℚ)+1) / ((z : ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) :
    (∑ z ∈ S, (1 : ℚ) / z) ≤ 4 / (2097 * ((S.card : ℚ)+3)) := by
  let d : ℚ := (S.card : ℚ)+3
  let f (z : ℕ) : ℚ := d / ((z : ℚ)-2-(S.card:ℚ))
  have d_pos : 0 < d := by dsimp [d]; positivity
  have pos {z : ℕ} (hz : z ∈ S) : 0 < (z : ℚ)-2-(S.card:ℚ) := by
    have h : (S.card : ℚ)+3 ≤ z := by exact_mod_cast size z hz
    linarith
  have nf (z : ℕ) (hz : z ∈ S) : 0 ≤ f z := div_nonneg d_pos.le (pos hz).le
  have comp : d * (∑ z ∈ S, (1 : ℚ)/z) ≤ ∑ z ∈ S, f z := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z hz
    rw [show d * ((1:ℚ)/z) = d/z by ring]
    exact div_le_div_of_nonneg_left d_pos.le (pos hz)
      (by linarith [Nat.cast_nonneg (α := ℚ) S.card])
  have same : (∏ z ∈ S, (1 + f z)) =
      ∏ z ∈ S, (((z : ℚ)+1) / ((z : ℚ)-2-(S.card:ℚ))) := by
    apply Finset.prod_congr rfl
    intro z hz
    dsimp [f, d]
    field_simp [(pos hz).ne']
    ring
  have h := sum_add_one_le_prod S f nf
  rw [same] at h
  have single : d * (∑ z ∈ S, (1 : ℚ)/z) ≤ 4/2097 := by
    linarith only [comp, h, thin]
  have scored := mul_le_mul_of_nonneg_left single (by norm_num : (0 : ℚ) ≤ 2097)
  apply (le_div_iff₀ (mul_pos (by norm_num) d_pos)).mpr
  change (∑ z ∈ S, (1 : ℚ)/z) * (2097 * d) ≤ 4
  nlinarith only [scored]

/-- A single thinness factor already forces its base well above half the
finite successor search range at cardinality one billion. -/
theorem large_repeated_base {s z : ℕ} (hs : 1000000000 ≤ s)
    (size : s + 3 ≤ z)
    (thin : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (s : ℚ)) ≤ 2101/2097) :
    500000000000 < z := by
  have sz : (s : ℚ) + 3 ≤ z := by exact_mod_cast size
  have big : (1000000000 : ℚ) ≤ s := by exact_mod_cast hs
  have hn := (div_le_iff₀ (show 0 < (z : ℚ) - 2 - (s : ℚ) by linarith)).mp thin
  have bz : (500000000000 : ℚ) < z := by linarith only [hn, big]
  exact_mod_cast bz

theorem kernel_error {η : ℚ}
    (small : η ≤ 4 / (2097 * (1000000000 + 3))) :
    1 / (2:ℚ)^64 + η / 500000000000 + 3*η/(1-η) < 6/1000000000000 := by
  let bound : ℚ := 4 / (2097 * (1000000000 + 3))
  have bound_lt : bound < 1 := by norm_num [bound]
  have sη : η ≤ bound := small
  have mono : 3 * η / (1-η) ≤ 3*bound/(1-bound) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith only [sη]
  calc
    _ ≤ 1 / (2:ℚ)^64 + bound / 500000000000 + 3*bound/(1-bound) := by
      have low := div_le_div_of_nonneg_right sη (by norm_num : (0:ℚ) ≤ 500000000000)
      linarith only [low, mono]
    _ < _ := by norm_num [bound]

#print axioms sum_add_one_le_prod
#print axioms prod_loss
#print axioms path_cap
#print axioms new_prime_cutoff
#print axioms thin_reciprocal_bound
#print axioms large_repeated_base
#print axioms kernel_error

end Erdos1052KernelBound
