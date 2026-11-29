import PathProfileData

namespace Erdos1052Row47Paths

open Finset

def vettedMultipliers : List ℕ := [2,4,6,8,12,16,18,24,32,36,48,54,64,72]

private theorem even_multipliers_are_vetted :
    ∀ m : Fin 94, 2 ≤ m.val → m.val%2=0 → ordCompl[2] m.val ∣ 81 →
      m.val ∈ vettedMultipliers := by decide +kernel

private def sieveDivisors : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
    101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197]

def passesSieve (v : ℕ) : Prop := if v≤197 then v.Prime else v.gcd sieveDivisors.prod=1

instance (v : ℕ) : Decidable (passesSieve v) := by
  unfold passesSieve
  infer_instance

theorem prime_passes_sieve {v : ℕ} (hp : v.Prime) : passesSieve v := by
  by_cases small : v≤197
  · simpa [passesSieve,small] using hp
  have free : ¬v∣sieveDivisors.prod := by
    intro h
    obtain ⟨r,hr,div⟩ := (Prime.dvd_prod_iff hp.prime).mp h
    have props : ∀ r∈sieveDivisors, 0<r ∧ r≤197 := by decide +kernel
    exact small ((Nat.le_of_dvd (props r hr).1 div).trans (props r hr).2)
  simpa [passesSieve,small] using (hp.coprime_iff_not_dvd.mpr free).gcd_eq_one

def viable (b r m : ℕ) : Prop :=
  passesSieve (m*r-1) ∧ ((ordCompl[2] m ∣ 3^b) ∨ 20000 ≤ m*r-1) ∧
    m*r-1 ∉ ({7,17,23,31,47,67,83,331,661}:Finset ℕ)

instance (b r m : ℕ) : Decidable (viable b r m) := by
  unfold viable
  infer_instance

def viableMultipliers (b r : ℕ) : List ℕ := vettedMultipliers.filter (fun m => decide (viable b r m))

theorem viable_of_multiplier {b r m : ℕ} (h : m∈multipliers b r) : m∈viableMultipliers b r := by
  obtain ⟨range,even,odd,rest⟩ := Finset.mem_filter.mp h
  have bounds := Finset.mem_Ico.mp range
  exact List.mem_filter.mpr
    ⟨even_multipliers_are_vetted ⟨m,bounds.2⟩ bounds.1 even odd,decide_eq_true ⟨prime_passes_sieve rest.1,rest.2⟩⟩


def scale : ℕ := 1000000000

def upperDiv (n d : ℕ) : ℕ := (n+d-1)/d

private theorem upperDiv_scaled (n d : ℕ) (dp : 0<d) :
    (n:ℚ)/(d:ℚ) ≤ (upperDiv (n*scale) d:ℚ)/(scale:ℚ) := by
  have h := Nat.div_add_mod (n*scale+d-1) d
  have rem := Nat.mod_lt (n*scale+d-1) dp
  have bound : n*scale ≤ d * upperDiv (n*scale) d := by
    unfold upperDiv
    omega
  have dq : (0:ℚ)<d := by exact_mod_cast dp
  have sq : (0:ℚ)<scale := by norm_num [scale]
  have num : (n:ℚ)*scale ≤ (d:ℚ)*upperDiv (n*scale) d := by exact_mod_cast bound
  apply (div_le_div_iff₀ dq sq).mpr
  linarith

private theorem roundGeneric {r : ℕ} (r3 : 3<r) :
    generic r ≤ (upperDiv (2*scale) (r-1):ℚ)/scale := by
  have h := upperDiv_scaled 2 (r-1) (by omega)
  simpa [generic,Nat.cast_sub (show 1≤r by omega)] using h

private theorem roundTail {r : ℕ} (r3 : 3<r) :
    tail r ≤ (upperDiv (2*scale) (94*r-2):ℚ)/scale := by
  have h := upperDiv_scaled 2 (94*r-2) (by omega)
  simpa [tail,Nat.cast_sub (show 2≤94*r by omega)] using h

private theorem roundCost (r : ℕ) :
    cost r ≤ (upperDiv scale (r+1):ℚ)/scale := by
  simpa [cost] using upperDiv_scaled 1 (r+1) (by omega)

def natMax : List ℕ → ℕ → ℕ
  | [], x => x
  | v::xs, x => natMax xs (max v x)

private theorem natMax_initial (xs : List ℕ) (x : ℕ) : x ≤ natMax xs x := by
  induction xs generalizing x with
  | nil => exact le_rfl
  | cons a xs ih => exact (le_max_right _ _).trans (ih _)

private theorem natMax_member {xs : List ℕ} {v : ℕ} (mem : v∈xs) (x : ℕ) :
    v ≤ natMax xs x := by
  induction xs generalizing x with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with rfl|rest
    · exact (le_max_left _ _).trans (natMax_initial xs _)
    · exact ih rest _

def integerCap (b : ℕ) : ℕ → ℕ → ℕ
  | 0,r => upperDiv (2*scale) (r-1)
  | d+1,r => if 20000≤r then upperDiv (2*scale) (r-1) else
    upperDiv scale (r+1)+natMax
      ((viableMultipliers b r).map (fun m => integerCap b d (m*r-1)))
      (upperDiv (2*scale) (94*r-2))

private theorem cast_scaled_le {v w : ℕ} (h : v≤w) :
    (v:ℚ)/scale ≤ (w:ℚ)/scale := by
  apply div_le_div_of_nonneg_right (by exact_mod_cast h)
  norm_num [scale]

theorem potential_le_integer (b d r : ℕ) (r3 : 3<r) :
    potential b d r ≤ (integerCap b d r:ℚ)/scale := by
  induction d generalizing r with
  | zero => exact roundGeneric r3
  | succ d ih =>
    change min (potential b d r) (if 20000≤r then generic r else
      cost r+(gains (fun i => potential b d i) b r).max' (gains_nonempty ..)) ≤ _
    apply (min_le_right _ _).trans
    rw [integerCap]
    split_ifs
    · exact roundGeneric r3
    let vals := (viableMultipliers b r).map (fun m => integerCap b d (m*r-1))
    let t := upperDiv (2*scale) (94*r-2)
    have cap : (gains (fun i => potential b d i) b r).max' (gains_nonempty ..) ≤
        (natMax vals t:ℚ)/scale := by
      apply Finset.max'_le
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hm
      · exact (roundTail r3).trans (cast_scaled_le (natMax_initial vals t))
      · obtain ⟨m,allowed,rfl⟩ := Finset.mem_image.mp hm
        have m2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp allowed).1).1
        have grow := Nat.mul_le_mul_right r m2
        have vr : 3<m*r-1 := by omega
        have member : integerCap b d (m*r-1)∈vals :=
          List.mem_map.mpr ⟨m,viable_of_multiplier allowed,rfl⟩
        exact (ih _ vr).trans (cast_scaled_le (natMax_member member t))
    exact (add_le_add (roundCost r) cap).trans_eq (by dsimp [vals,t]; push_cast; ring)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem integer_table : ∀ b : Fin 5, ∀ r∈smallCandidates,
    integerCap b.val 3 r ≤ 1000*scaled b.val r := by decide +kernel

theorem integer_checked : ∀ b : Fin 5, ∀ r∈smallCandidates,
    potential b.val 3 r ≤ (scaled b.val r:ℚ)/1000000 := by
  intro b r hr
  have positive : ∀ r∈smallCandidates,3<r := by decide +kernel
  apply (potential_le_integer _ _ _ (positive r hr)).trans
  calc
    _ ≤ ((1000*scaled b.val r:ℕ):ℚ)/scale := cast_scaled_le (integer_table b r hr)
    _ = _ := by push_cast; norm_num [scale] <;> ring

end Erdos1052Row47Paths

#print axioms Erdos1052Row47Paths.potential_le_integer
#print axioms Erdos1052Row47Paths.integer_checked
