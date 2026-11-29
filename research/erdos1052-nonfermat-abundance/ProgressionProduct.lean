import Mathlib

/-! A rational upper bound for repeated prime-power factors in one progression. -/

namespace Erdos1052NonFermat

open Finset

def mass (S : Finset ℕ) (e : ℕ → ℕ) : ℚ :=
  ∏ p ∈ S, (1 + 1/(p:ℚ)^(e p))

private def window (K : ℕ) (i : ℕ) : ℚ :=
  1 + 2/((K:ℚ)*((K:ℚ)+2)*((i:ℚ)+1))

private theorem one_le_window {K i : ℕ} (hK : 3 ≤ K) : 1 ≤ window K i := by
  have positive : 0 < (K:ℚ) := by exact_mod_cast (show 0 < K by omega)
  unfold window
  exact le_add_of_nonneg_right (by positivity)

private theorem one_le_window_ratio {K i : ℕ} (hK : 3 ≤ K) :
    1 ≤ window K i / window K (i+1) := by
  have zone := one_le_window (i:=i+1) hK
  apply (le_div_iff₀ (zero_lt_one.trans_le zone)).mpr
  rw [one_mul]
  have k : 0 < (K:ℚ) := by exact_mod_cast (show 0 < K by omega)
  unfold window
  push_cast
  gcongr; linarith

private theorem ratio_formula {K i : ℕ} (hK : 3 ≤ K) :
    window K i / window K (i+1) =
      1 + 2 / (((i:ℚ)+1)*((K:ℚ)*((K:ℚ)+2)*((i:ℚ)+2)+2)) := by
  have k : 0 < (K:ℚ) := by exact_mod_cast (show 0 < K by omega)
  have den : window K (i+1) ≠ 0 := (zero_lt_one.trans_le (one_le_window hK)).ne'
  unfold window at den ⊢
  push_cast at den ⊢
  field_simp; ring

private theorem pointwise {K i p e : ℕ} (hK : 3 ≤ K)
    (hp : p=K*(i+1)+1) (he : 2 ≤ e) :
    1 + 1/(p:ℚ)^e ≤ window K i/window K (i+1) := by
  let k : ℚ := K
  let m : ℚ := (i:ℚ)+1
  have hk : 3 ≤ k := by dsimp [k]; exact_mod_cast hK
  have hm : 1 ≤ m := by dsimp [m]; exact le_add_of_nonneg_left (by positivity)
  have kk : 0 < k := by linarith
  have mm : 0 < m := by linarith
  have pp : (p:ℚ)=k*m+1 := by dsimp [k,m]; exact_mod_cast hp
  have pos : 0 < (p:ℚ) := by rw [pp]; positivity
  have large : 1 ≤ (p:ℚ) := by rw [pp]; linarith [mul_nonneg kk.le mm.le]
  have inv := one_div_le_one_div_of_le (by positivity : 0 < (p:ℚ)^2)
    (pow_le_pow_right₀ large he)
  rw [ratio_formula hK]
  apply add_le_add_right
  apply le_trans inv
  have hsucc : (i:ℚ)+2 = m+1 := by dsimp [m]; ring
  rw [hsucc]
  change 1/(p:ℚ)^2 ≤ 2/(m*(k*(k+2)*(m+1)+2))
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hl : 1 ≤ (k-2)*m := one_le_mul_of_one_le_of_one_le (by linarith) hm
  have hb : k ≤ k*(k-2)*m := by
    rw [mul_assoc]
    simpa using mul_le_mul_of_nonneg_left hl kk.le
  have diff : 0 ≤ (m-1)*(k*(k-2)*m-2) :=
    mul_nonneg (sub_nonneg.mpr hm) (by linarith)
  have identity : 2*(k*m+1)^2 - m*(k*(k+2)*(m+1)+2) =
       (m-1)*(k*(k-2)*m-2) := by ring
  rw [pp]
  nlinarith only [diff,identity]

/-- A finite set of distinct bases in the progression K+1, 2K+1, ... has
total repeated-factor abundancy at most 1+2/(K(K+2)). -/
theorem progression_mass {K : ℕ} (hK : 3 ≤ K) (S : Finset ℕ) (e : ℕ → ℕ)
    (positions : ∀ p∈S, ∃ i : ℕ, p=K*(i+1)+1)
    (exponents : ∀ p∈S, 2 ≤ e p) :
    mass S e ≤ 1 + 2/((K:ℚ)*((K:ℚ)+2)) := by
  classical
  choose! j hj using positions
  have inj : Set.InjOn j S := by
    intro p pm q qm equal
    simpa [equal] using (hj p pm).trans (by rw [equal, ←hj q qm])
  let T := S.image j
  let n := T.sup id + 1
  have inRange : T ⊆ range n := by
    intro q hq
    exact mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hq))
  let f := fun i => window K i / window K (i+1)
  have lower (i : ℕ) : 1 ≤ f i := one_le_window_ratio hK
  have nonzero (i : ℕ) : window K i ≠ 0 :=
    (zero_lt_one.trans_le (one_le_window hK)).ne'
  have telescopes (m : ℕ) : (∏ i∈range m, f i) = window K 0 / window K m := by
    induction m with
    | zero => simp [nonzero]
    | succ m ih =>
      rw [prod_range_succ, ih]
      dsimp only [f]
      field_simp [nonzero]
  calc
    mass S e ≤ ∏ p∈S, f (j p) := by
      unfold mass
      apply prod_le_prod
      · intro p hp
        have p0 : (0:ℚ) ≤ p := by positivity
        positivity
      · intro p hp
        exact pointwise hK (hj p hp) (exponents p hp)
    _ = ∏ i∈T, f i := (prod_image inj).symm
    _ ≤ ∏ i∈range n, f i :=
      prod_le_prod_of_subset_of_one_le inRange (fun i _ => zero_le_one.trans (lower i))
        (fun i _ _ => lower i)
    _ = window K 0 / window K n := telescopes n
    _ ≤ window K 0 :=
      div_le_self (zero_le_one.trans (one_le_window hK)) (one_le_window hK)
    _ = _ := by simp [window]

end Erdos1052NonFermat

#print axioms Erdos1052NonFermat.progression_mass
