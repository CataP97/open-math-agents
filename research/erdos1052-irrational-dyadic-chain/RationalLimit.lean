import PeriodicChain

/-! The normalized endpoint of an infinite pure dyadic prime chain is irrational. -/

namespace Erdos1052Unary

open Finset Filter
open scoped Topology

private theorem step_exp_le {B t : ℤ} {e f : ℕ} (ht : 0 < t)
    (hl : B < 2 ^ f * t) (hr : 2 ^ e * t ≤ 2 * B) : e ≤ f := by
  by_contra! hh
  have hp : (2 : ℤ) ^ (f + 1) ≤ (2 : ℤ) ^ e :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hmul := mul_le_mul_of_nonneg_right hp ht.le
  rw [pow_succ] at hmul
  nlinarith only [hl, hr, hmul]

/-- An integer tail trapped in a fixed finite interval would make the exponents periodic. -/
theorem no_bounded_integer_tail (C : DyadicPrimeChain) (B : ℕ) (state : ℕ → ℤ)
    (inBounds : ∀ i, 0 < state i ∧ state i ≤ (B : ℤ))
    (step : ∀ i, state (i + 1) + B = (2 : ℤ) ^ C.exponent i * state i) : False := by
  have range_step (i : ℕ) : (B : ℤ) < (2 : ℤ) ^ C.exponent i * state i ∧
      (2 : ℤ) ^ C.exponent i * state i ≤ 2 * (B : ℤ) := by
    rw [← step]
    obtain ⟨hl,hh⟩ := inBounds (i+1)
    omega
  have deterministic {i j : ℕ} (he : state i = state j) :
      C.exponent i = C.exponent j ∧ state (i + 1) = state (j + 1) := by
    obtain ⟨il, ir⟩ := range_step i
    obtain ⟨jl, jr⟩ := range_step j
    rw [← he] at jl jr
    have eq : C.exponent i = C.exponent j := le_antisymm
      (step_exp_le (inBounds i).1 jl ir) (step_exp_le (inBounds i).1 il jr)
    have hstep := step i
    rw [eq, he, ← step j] at hstep
    exact ⟨eq, add_right_cancel hstep⟩
  let encode (i : ℕ) : Fin (B+1) := ⟨(state i).toNat, by
    have := (inBounds i).2
    omega⟩
  obtain ⟨i₀, j₀, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite encode
  have heq' : state i₀ = state j₀ := by
    have h := congrArg Fin.val heq
    change (state i₀).toNat = (state j₀).toNat at h
    have := (inBounds i₀).1
    have := (inBounds j₀).1
    omega
  have repetition : ∃ i j : ℕ, i < j ∧ state i = state j := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨i₀,j₀,hlt,heq'⟩
    · exact ⟨j₀,i₀,hlt,heq'.symm⟩
  obtain ⟨i,j,hij,hs⟩ := repetition
  have repeated (n : ℕ) : state (i+n) = state (j+n) := by
    induction n with
    | zero => simpa using hs
    | succ n ih => simpa only [Nat.add_assoc] using (deterministic ih).2
  have hp : Function.Periodic (fun n => C.exponent (i+n)) (j-i) := by
    intro n
    have he : i + (n + (j-i)) = j + n := by omega
    change C.exponent (i+(n+(j-i))) = C.exponent (i+n)
    rw [he]
    exact (deterministic (repeated n)).1.symm
  exact not_eventually_periodic_exponents C i (by omega : 0 < j-i) hp

def scaleExponent (C : DyadicPrimeChain) (n : ℕ) : ℕ :=
  ∑ j ∈ range n, C.exponent j

private theorem scale_succ (C : DyadicPrimeChain) (n : ℕ) :
    scaleExponent C (n+1) = scaleExponent C n + C.exponent n :=
  sum_range_succ _ _

noncomputable def normalized (C : DyadicPrimeChain) (n : ℕ) : ℝ :=
  (C.value n : ℝ) / (2 : ℝ) ^ scaleExponent C n

private noncomputable def floorNormalized (C : DyadicPrimeChain) (n : ℕ) : ℝ :=
  ((C.value n : ℝ) - 1) / (2 : ℝ) ^ scaleExponent C n

private theorem normalized_step (C : DyadicPrimeChain) (n : ℕ) :
    normalized C (n+1) < normalized C n := by
  have hr : (C.value (n+1) : ℝ) + 1 = (2 : ℝ) ^ C.exponent n * C.value n := by
    exact_mod_cast C.advance n
  have hlt : (C.value (n+1) : ℝ) < (2 : ℝ) ^ C.exponent n * C.value n := by linarith
  simp only [normalized, scale_succ, pow_add]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  simpa only [mul_assoc, mul_left_comm, mul_comm] using
    mul_lt_mul_of_pos_right hlt (pow_pos (by norm_num : (0:ℝ)<2) (scaleExponent C n))

private theorem floor_step (C : DyadicPrimeChain) (n : ℕ) :
    floorNormalized C n ≤ floorNormalized C (n+1) := by
  have hr : (C.value (n+1) : ℝ) + 1 = (2 : ℝ) ^ C.exponent n * C.value n := by
    exact_mod_cast C.advance n
  have hp : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ C.exponent n :=
    pow_le_pow_right₀ (by norm_num) (C.positive n)
  have hle : ((C.value n : ℝ)-1) * (2 : ℝ) ^ C.exponent n ≤ (C.value (n+1) : ℝ)-1 := by
    rw [pow_one] at hp
    nlinarith only [hr, hp]
  simp only [floorNormalized, scale_succ, pow_add]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simpa only [mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_of_nonneg_right hle (pow_nonneg (by norm_num : (0:ℝ)≤2) (scaleExponent C n))

private theorem limit_interval (C : DyadicPrimeChain) {L : ℝ}
    (ht : Tendsto (normalized C) atTop (𝓝 L)) (n : ℕ) :
    floorNormalized C n ≤ L ∧ L < normalized C n := by
  have ha := (strictAnti_nat_of_succ_lt (normalized_step C)).antitone
  have hm := monotone_nat_of_le_succ (floor_step C)
  constructor
  · apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop n] with j hj
    apply (hm hj).trans
    unfold floorNormalized normalized
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · have hL : L ≤ normalized C (n+1) := by
      apply le_of_tendsto ht
      filter_upwards [eventually_ge_atTop (n+1)] with j hj
      exact ha hj
    exact hL.trans_lt (normalized_step C n)

/-- Every limiting normalized endpoint is outside the range of the rationals. -/
theorem no_rational_normalized_limit (C : DyadicPrimeChain) (r : ℚ) :
    ¬ Tendsto (normalized C) atTop (𝓝 (r : ℝ)) := by
  intro hlim
  let state (i : ℕ) : ℤ := (r.den : ℤ) * (C.value i : ℤ) -
    r.num * (2 : ℤ) ^ scaleExponent C i
  apply no_bounded_integer_tail C r.den state
  · intro n
    obtain ⟨hlo, hhi⟩ := limit_interval C hlim n
    rw [floorNormalized, div_le_iff₀ (by positivity)] at hlo
    rw [normalized, lt_div_iff₀ (by positivity)] at hhi
    have hD : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
    have hmul : (r : ℝ) * (2 : ℝ)^scaleExponent C n * (r.den : ℝ) =
        (r.num : ℝ) * (2 : ℝ)^scaleExponent C n := by
      rw [Rat.cast_def]
      field_simp
    have hp := mul_lt_mul_of_pos_right hhi hD
    have hq := mul_le_mul_of_nonneg_right hlo hD.le
    rw [hmul] at hp hq
    have he : (state n : ℝ) = (r.den : ℝ) * (C.value n : ℝ) -
        (r.num : ℝ) * (2 : ℝ)^scaleExponent C n := by
      simp only [state, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
    have hb : (0 : ℝ) < (state n : ℝ) ∧ (state n : ℝ) ≤ r.den := by
      rw [he]
      constructor <;> nlinarith only [hp, hq]
    exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
  · intro n
    have he : (C.value (n+1) : ℤ) + 1 = (2 : ℤ)^C.exponent n * (C.value n : ℤ) := by
      exact_mod_cast C.advance n
    simp only [state, scale_succ, pow_add]
    linear_combination (r.den : ℤ) * he

theorem irrational_normalized_limit (C : DyadicPrimeChain) :
    ∃ L : ℝ, Tendsto (normalized C) atTop (𝓝 L) ∧ Irrational L := by
  have hb : BddBelow (Set.range (normalized C)) := ⟨0, by
    rintro _ ⟨n,rfl⟩; unfold normalized; positivity⟩
  have ht := tendsto_atTop_ciInf (strictAnti_nat_of_succ_lt (normalized_step C)).antitone hb
  refine ⟨_, ht, ?_⟩
  rintro ⟨r, hr⟩
  exact no_rational_normalized_limit C r (by rw [hr]; exact ht)

/-- The abundance contributed by the vertices above the starting prime telescopes. -/
theorem abundance_telescope (C : DyadicPrimeChain) (n : ℕ) :
    (∏ j ∈ range n, ((C.value (j+1) : ℝ) + 1) / (C.value (j+1) : ℝ)) =
      (C.value 0 : ℝ) / normalized C n := by
  induction n with
  | zero =>
    simp only [range_zero, prod_empty, normalized, scaleExponent, sum_empty, pow_zero, div_one]
    exact (div_self (by exact_mod_cast (C.prime 0).ne_zero)).symm
  | succ n ih =>
    rw [prod_range_succ, ih]
    simp only [normalized, scale_succ, pow_add]
    have hp : (C.value n : ℝ) ≠ 0 := by exact_mod_cast (C.prime n).ne_zero
    have hpn : (C.value (n+1) : ℝ) ≠ 0 := by exact_mod_cast (C.prime (n+1)).ne_zero
    have hr : (C.value (n+1) : ℝ) + 1 = (2 : ℝ) ^ C.exponent n * C.value n := by
      exact_mod_cast C.advance n
    rw [hr]
    field_simp [hp, hpn]

theorem irrational_abundance_limit (C : DyadicPrimeChain) :
    ∃ L : ℝ, Tendsto
      (fun n => ∏ j ∈ range n, ((C.value (j+1) : ℝ) + 1) / (C.value (j+1) : ℝ))
      atTop (𝓝 L) ∧ Irrational L := by
  obtain ⟨L, ht, hi⟩ := irrational_normalized_limit C
  have hlo := (limit_interval C ht 0).1
  simp only [floorNormalized, scaleExponent, range_zero, sum_empty, pow_zero, div_one] at hlo
  have hp : (2 : ℝ) ≤ C.value 0 := by exact_mod_cast (C.prime 0).two_le
  have hz : 0 < L := by linarith
  refine ⟨(C.value 0 : ℝ) / L, ?_, ?_⟩
  · simp only [abundance_telescope]
    exact tendsto_const_nhds.div ht hz.ne'
  · rintro ⟨r, he⟩
    apply hi
    refine ⟨(C.value 0 : ℚ) / r, ?_⟩
    rw [Rat.cast_div, Rat.cast_natCast, he]
    have hpn : (C.value 0 : ℝ) ≠ 0 := by linarith
    field_simp [hpn, hz.ne']

#print axioms no_bounded_integer_tail
#print axioms no_rational_normalized_limit
#print axioms irrational_normalized_limit
#print axioms abundance_telescope
#print axioms irrational_abundance_limit

end Erdos1052Unary
