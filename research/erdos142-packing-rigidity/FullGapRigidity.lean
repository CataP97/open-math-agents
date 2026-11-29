import FormalConjectures.ErdosProblems.«142»
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import ResiduePacking

/-! Exact finite sizes from disjoint consecutive progressions and residue classes. -/

namespace Erdos142FinitePacking

open Erdos142

private theorem term_mem {P : Set ℕ} {a d i k : ℕ}
    (h : P.IsAPOfLengthWith (k : ℕ∞) a d) (hi : i < k) :
    a + i * d ∈ P := by
  rw [h.eq]
  exact ⟨i, by exact_mod_cast hi, rfl⟩

private theorem step_bounds {P : Set ℕ} {a d k N : ℕ} (hk : 2 ≤ k)
    (h : P.IsAPOfLengthWith (k : ℕ∞) a d) (sub : P ⊆ Set.Icc 1 N) :
    0 < d ∧ 1 ≤ a ∧ a + (k - 1) * d ≤ N := by
  have dpos : 0 < d := by
    by_contra! nd
    have d0 : d = 0 := by omega
    subst d
    have eq : P = {a} := by
      ext x
      rw [h.eq]
      simp only [nsmul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, hi, e⟩
        exact e.symm
      · rintro rfl
        exact ⟨0, by exact_mod_cast (show 0 < k by omega), rfl⟩
    have card := h.card
    rw [eq] at card
    have bad : (1 : ℕ∞) = (k : ℕ∞) := by simpa using card
    have eqk : 1 = k := by exact_mod_cast bad
    omega
  have first := sub (term_mem h (show 0 < k by omega))
  have last := sub (term_mem h (show k - 1 < k by omega))
  exact ⟨dpos, by simpa using first.1, last.2⟩

private theorem consecutive (a k : ℕ) (hk : 0 < k) :
    (Set.Icc a (a + (k - 1))).IsAPOfLength (k : ℕ∞) := by
  refine ⟨a, 1, ?_, ?_⟩
  · change (Set.Icc a (a + (k - 1))).encard = (k : ℕ∞)
    rw [← Finset.coe_Icc, Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc]
    norm_cast
    omega
  · ext x
    simp only [Set.mem_Icc, Set.mem_ofPred_eq, Nat.nsmul_eq_mul, mul_one]
    constructor
    · intro hx
      exact ⟨x - a, by exact_mod_cast (show x - a < k by omega), by omega⟩
    · rintro ⟨i, hi, rfl⟩
      have hi' : i < k := by exact_mod_cast hi
      omega

private theorem extremal_le {k N upper : ℕ} (hk : 2 ≤ k)
    (bound : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (A : Set ℕ).IsAPOfLengthFree (k : ℕ∞) → A.card ≤ upper) :
    Erdos142.r k N ≤ upper := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le
  · refine ⟨0, ∅, Finset.empty_subset _, ?_, by simp⟩
    intro P hP ap
    have empty : P = ∅ := Set.subset_empty_iff.mp (by simpa using hP)
    exact False.elim (Set.not_isAPOfLength_empty
      (by exact_mod_cast (show 0 < k by omega)) (empty ▸ ap))
  rintro _ ⟨A, hA, free, rfl⟩
  exact bound A hA free

private theorem le_extremal {k N : ℕ} {A : Finset ℕ} (sub : A ⊆ Finset.Icc 1 N)
    (free : (A : Set ℕ).IsAPOfLengthFree (k : ℕ∞)) :
    A.card ≤ Erdos142.r k N := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨A, sub, free, rfl⟩
  refine ⟨(Finset.Icc 1 N).card, ?_⟩
  rintro _ ⟨B, hB, _, rfl⟩
  exact Finset.card_le_card hB

private theorem missing_blocks {k a N : ℕ} {A : Finset ℕ} (hk : 2 ≤ k)
    (free : (A : Set ℕ).IsAPOfLengthFree (k : ℕ∞)) :
    N / k ≤ ((Finset.Icc (a + 1) (a + N)) \ A).card := by
  classical
  let blocks := Finset.range (N / k)
  let missing := Finset.Icc (a + 1) (a + N) \ A
  have missing_in_block (j : blocks) :
      ∃ x : ℕ, x ∈ missing ∧ a + j.val * k + 1 ≤ x ∧ x ≤ a + (j.val + 1) * k := by
    let S := Set.Icc (a + j.val * k + 1) (a + j.val * k + 1 + (k - 1))
    have inside : ∀ x ∈ S, x ∈ Finset.Icc (a + 1) (a + N) := by
      intro x hx
      have hix : j.val < N / k := Finset.mem_range.mp j.property
      have upper := Nat.mul_le_mul_right k (show j.val + 1 ≤ N / k by omega)
      have whole := Nat.div_mul_le_self N k
      rcases hx with ⟨low, high⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by rw [Nat.add_mul] at upper; omega⟩
    have nsub : ¬ S ⊆ (A : Set ℕ) := by
      intro sub
      have ap := consecutive (a + j.val * k + 1) k (by omega)
      have bad := free S sub ap
      have small : k ≤ 1 := by exact_mod_cast bad
      omega
    obtain ⟨x, hx, notA⟩ := Set.not_subset.mp nsub
    have bound : a + j.val * k + 1 ≤ x ∧ x ≤ a + (j.val + 1) * k := by
      rcases hx with ⟨low, high⟩
      rw [Nat.add_mul]
      exact ⟨low, by omega⟩
    exact ⟨x, Finset.mem_sdiff.mpr ⟨inside x hx, notA⟩, bound⟩
  choose f hf hlo hhi using missing_in_block
  let embedding : blocks → missing := fun j => ⟨f j, hf j⟩
  have injective : Function.Injective embedding := by
    intro i j h
    have same : f i = f j := congrArg Subtype.val h
    apply Subtype.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with lt | gt
    · have order := Nat.mul_le_mul_right k (show i.val + 1 ≤ j.val by omega)
      have left := hhi i
      have right := hlo j
      omega
    · have order := Nat.mul_le_mul_right k (show j.val + 1 ≤ i.val by omega)
      have left := hhi j
      have right := hlo i
      omega
  simpa [blocks, missing] using Finset.card_le_card_of_injective injective

/-- Each full block of length k must omit a different element. -/
theorem block_upper {k N : ℕ} (hk : 2 ≤ k) :
    Erdos142.r k N ≤ N - N / k := by
  apply extremal_le hk
  intro A hA free
  have count := missing_blocks (a := 0) (N := N) hk free
  simp only [zero_add, Finset.card_sdiff_of_subset hA, Nat.card_Icc] at count
  have cardA : A.card ≤ N := (Finset.card_le_card hA).trans_eq (by simp [Nat.card_Icc])
  omega

private theorem split_at_omission {x N : ℕ} {A : Finset ℕ}
    (x1 : 1 ≤ x) (xN : x ≤ N) (notA : x ∉ A) :
    (Finset.Icc 1 (x - 1) \ A).card + (Finset.Icc (x + 1) N \ A).card + 1 ≤ 
      (Finset.Icc 1 N \ A).card := by
  classical
  let L := Finset.Icc 1 (x - 1) \ A
  let R := Finset.Icc (x + 1) N \ A
  have disjoint : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro y hL hR
    have le := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hL).1).2
    have ge := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hR).1).1
    omega
  have new : x ∉ L ∪ R := by
    intro hx
    rcases Finset.mem_union.mp hx with hL | hR
    · have le := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hL).1).2
      omega
    · have ge := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hR).1).1
      omega
  have inside : insert x (L ∪ R) ⊆ Finset.Icc 1 N \ A := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨x1, xN⟩, notA⟩
    · rcases Finset.mem_union.mp hy with hL | hR
      · obtain ⟨hi, outside⟩ := Finset.mem_sdiff.mp hL
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hi).1, by have := (Finset.mem_Icc.mp hi).2; omega⟩, outside⟩
      · obtain ⟨hi, outside⟩ := Finset.mem_sdiff.mp hR
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr
          ⟨by have := (Finset.mem_Icc.mp hi).1; omega, (Finset.mem_Icc.mp hi).2⟩, outside⟩
  have count := Finset.card_le_card inside
  rwa [Finset.card_insert_of_notMem new, Finset.card_union_of_disjoint disjoint] at count

/-- An ordered choice of omissions in columns 1 through s adds s to the block count. -/
theorem ordered_column_omissions {k s t : ℕ} {A : Finset ℕ} (hk : 2 ≤ k)
    (free : (A : Set ℕ).IsAPOfLengthFree (k : ℕ∞))
    (j : Fin s → ℕ) (mono : Monotone j) (bound : ∀ i, j i ≤ t)
    (holes : ∀ i, j i * k + (i.val + 1) ∉ A) :
    t + s ≤ (Finset.Icc 1 (t * k + s) \ A).card := by
  have kp : 0 < k := by omega
  induction s generalizing t with
  | zero =>
    have all := missing_blocks (a := 0) (N := t * k) hk free
    simpa [Nat.mul_div_cancel _ kp] using all
  | succ s ih =>
    let i : Fin (s + 1) := Fin.last s
    let row := j i
    let x := row * k + (s + 1)
    let N := t * k + (s + 1)
    have hrow : row ≤ t := bound i
    have x1 : 1 ≤ x := by dsimp [x]; omega
    have xN : x ≤ N := by
      have prod := Nat.mul_le_mul_right k hrow
      dsimp [x, N]
      omega
    have notA : x ∉ A := holes i
    have prior := ih (t := row) (j := fun u => j u.castSucc)
      (fun _ _ h => mono h) (fun u => mono (by
        change u.val ≤ s
        omega)) (fun u => holes u.castSucc)
    have left_length : x - 1 = row * k + s := rfl
    have left : row + s ≤ (Finset.Icc 1 (x - 1) \ A).card := by
      rwa [left_length]
    have right_length : x + (t - row) * k = N := by
      have distribute := Nat.add_mul (t - row) row k
      rw [Nat.sub_add_cancel hrow] at distribute
      dsimp [x, N]
      omega
    have right := missing_blocks (a := x) (N := (t - row) * k) hk free
    rw [right_length, Nat.mul_div_cancel _ kp] at right
    have sum := split_at_omission x1 xN notA
    change t + (s + 1) ≤ (Finset.Icc 1 N \ A).card
    omega

private theorem affine_hits_residue {k a d c : ℕ} (hk : 2 ≤ k) (cop : d.Coprime k) :
    ∃ i < k, ((a + i * d : ℕ) : ZMod k) = (c : ZMod k) := by
  let : NeZero k := ⟨by omega⟩
  let u := ZMod.unitOfCoprime d cop
  let i : ZMod k := ((c : ZMod k) - (a : ZMod k)) * (↑u⁻¹ : ZMod k)
  refine ⟨i.val, i.val_lt, ?_⟩
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  have ud : (↑u : ZMod k) = (d : ZMod k) := ZMod.coe_unitOfCoprime d cop
  change (a : ZMod k) + (((c : ZMod k) - (a : ZMod k)) * (↑u⁻¹ : ZMod k)) *
    (d : ZMod k) = (c : ZMod k)
  rw [← ud, mul_assoc, u.inv_mul, mul_one]
  ring

private theorem affine_hits_multiple {k a d : ℕ} (hk : 2 ≤ k) (cop : d.Coprime k) :
    ∃ i < k, k ∣ a + i * d := by
  obtain ⟨i, hi, eq⟩ := affine_hits_residue (a := a) (c := 0) hk cop
  exact ⟨i, hi, (ZMod.natCast_eq_zero_iff ..).mp (by simpa using eq)⟩

/-- The packing bound is attained when every admissible step is invertible modulo k. -/
theorem exact_of_coprime_steps {k N : ℕ} (hk : 2 ≤ k)
    (all : ∀ d : ℕ, 0 < d → (k - 1) * d < N → d.Coprime k) :
    Erdos142.r k N = N - N / k := by
  classical
  apply le_antisymm (block_upper hk)
  let interval := Finset.Icc 1 N
  let scale : ℕ ↪ ℕ := ⟨(k * ·), fun _ _ h => Nat.mul_left_cancel (by omega) h⟩
  let removed := (Finset.Icc 1 (N / k)).map scale
  have hin : removed ⊆ interval := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
    have h := Finset.mem_Icc.mp hj
    have length := (Nat.mul_le_mul_left k h.2).trans (Nat.mul_div_le N k)
    exact Finset.mem_Icc.mpr ⟨by change 1 ≤ k * j; exact Nat.mul_pos (by omega) (by omega), length⟩
  have free : ((interval \ removed : Finset ℕ) : Set ℕ).IsAPOfLengthFree (k : ℕ∞) := by
    intro P sub ap
    obtain ⟨a, d, h⟩ := ap
    have within : P ⊆ Set.Icc 1 N := by
      intro x hx
      exact Finset.mem_Icc.mp (Finset.mem_sdiff.mp (sub hx)).1
    obtain ⟨dp, a1, end_le⟩ := step_bounds hk h within
    obtain ⟨i, ik, j, eq⟩ := affine_hits_multiple (a := a) hk (all d dp (by omega))
    have member := Finset.mem_sdiff.mp (sub (term_mem h ik))
    have j1 : 1 ≤ j := by
      by_contra! bad
      have j0 : j = 0 := by omega
      rw [j0, mul_zero] at eq
      have leterm := Nat.le_add_right a (i * d)
      omega
    have jN : j ≤ N / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by
      rw [mul_comm, ← eq]
      exact (Finset.mem_Icc.mp member.1).2)
    exact False.elim (member.2 (Finset.mem_map.mpr
      ⟨j, Finset.mem_Icc.mpr ⟨j1, jN⟩, eq.symm⟩))
  have c : (interval \ removed).card = N - N / k := by
    rw [Finset.card_sdiff_of_subset hin]
    simp [interval, removed, Nat.card_Icc]
  rw [← c]
  exact le_extremal Finset.sdiff_subset free

/-- Prime lengths attain the packing bound on the full range of steps below k. -/
theorem prime_length {k N : ℕ} (prime : k.Prime) (size : N ≤ k * (k - 1)) :
    Erdos142.r k N = N - N / k := by
  apply exact_of_coprime_steps prime.two_le
  intro d dp hd
  have dk : d < k := by
    by_contra! kd
    have bigger := Nat.mul_le_mul_left (k - 1) kd
    rw [Nat.mul_comm (k - 1) k] at bigger
    omega
  exact (prime.coprime_iff_not_dvd.mpr
    (fun h => (not_lt_of_ge (Nat.le_of_dvd dp h)) dk)).symm

private def firstResidue (k : ℕ) (kp : 0 < k) : ℕ ↪ ℕ :=
  ⟨fun j => 1 + j * k, fun i j equal => by
    change 1 + i * k = 1 + j * k at equal
    exact Nat.mul_right_cancel kp (Nat.add_left_cancel equal)⟩

private theorem first_residue_ap {k : ℕ} (kp : 0 < k) :
    (((Finset.range k).map (firstResidue k kp) : Finset ℕ) : Set ℕ).IsAPOfLength (k : ℕ∞) := by
  refine ⟨1, k, ?_, ?_⟩
  · change (((Finset.range k).map (firstResidue k kp) : Finset ℕ) : Set ℕ).encard = (k : ℕ∞)
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_map, Finset.card_range]
  · ext x
    simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_range, Set.mem_ofPred_eq,
      Nat.nsmul_eq_mul, firstResidue]
    constructor
    · rintro ⟨i, hi, e⟩
      exact ⟨i, by exact_mod_cast hi, e⟩
    · rintro ⟨i, hi, e⟩
      exact ⟨i, by exact_mod_cast hi, e⟩

/-- At N = tk+1 with t at least k-1, the step-k progression requires one more omission. -/
theorem extra_omission {k t : ℕ} (hk : 2 ≤ k) (ht : k - 1 ≤ t) :
    Erdos142.r k (t * k + 1) ≤ t * k + 1 - (t + 1) := by
  classical
  apply extremal_le hk
  intro A hA free
  let N := t * k + 1
  have kp : 0 < k := by omega
  let P := (Finset.range k).map (firstResidue k kp)
  have nsub : ¬ (P : Set ℕ) ⊆ (A : Set ℕ) := by
    intro sub
    have small : k ≤ 1 := by exact_mod_cast free P sub (first_residue_ap kp)
    omega
  obtain ⟨x, inP, notA⟩ := Set.not_subset.mp nsub
  obtain ⟨j, hj, shape⟩ := Finset.mem_map.mp inP
  have jl : j ≤ k - 1 := by
    have := Finset.mem_range.mp hj
    omega
  have jt : j ≤ t := jl.trans ht
  change 1 + j * k = x at shape
  have hole : j * k + 1 ∉ A := by
    rw [Nat.add_comm, shape]
    exact notA
  have count := ordered_column_omissions (s := 1) hk free (fun _ => j)
    (fun _ _ _ => le_rfl) (fun _ => jt) (fun i => by
      have hh : i.val = 0 := by omega
      simpa [hh] using hole)
  rw [Finset.card_sdiff_of_subset hA, Nat.card_Icc] at count
  have cardA : A.card ≤ N := (Finset.card_le_card hA).trans_eq (by simp [N, Nat.card_Icc])
  change A.card ≤ N - (t + 1)
  omega

/-- For prime k the first new obstruction costs exactly one extra point. -/
theorem prime_first_gap {k : ℕ} (prime : k.Prime) :
    Erdos142.r k ((k - 1) * k + 1) = (k - 1) * k + 1 - k := by
  classical
  have hk := prime.two_le
  let N := (k - 1) * k + 1
  have upper := extra_omission (k := k) (t := k - 1) hk le_rfl
  rw [Nat.sub_add_cancel (show 1 ≤ k by omega)] at upper
  apply le_antisymm upper
  let interval := Finset.Icc 1 N
  let removed := (Finset.range k).map (firstResidue k prime.pos)
  have hin : removed ⊆ interval := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
    have jk := Finset.mem_range.mp hj
    have le := Nat.mul_le_mul_right k (show j ≤ k - 1 by omega)
    apply Finset.mem_Icc.mpr
    change 1 ≤ 1 + j * k ∧ 1 + j * k ≤ N
    dsimp [N]
    omega
  have free : ((interval \ removed : Finset ℕ) : Set ℕ).IsAPOfLengthFree (k : ℕ∞) := by
    intro P sub ap
    obtain ⟨a, d, progression⟩ := ap
    have within : P ⊆ Set.Icc 1 N := by
      intro x hx
      exact Finset.mem_Icc.mp (Finset.mem_sdiff.mp (sub hx)).1
    obtain ⟨dp, a1, endpoint⟩ := step_bounds hk progression within
    have dk : d ≤ k := by
      by_contra! gt
      have bigger := Nat.mul_lt_mul_of_pos_left gt (show 0 < k - 1 by omega)
      dsimp [N] at endpoint
      omega
    obtain ⟨i, ik, hit⟩ : ∃ i < k, ((a + i * d : ℕ) : ZMod k) = (1 : ℕ) := by
      rcases eq_or_lt_of_le dk with rfl | lt
      · have aeq : a = 1 := by dsimp [N] at endpoint; omega
        exact ⟨0, prime.pos, by simp [aeq]⟩
      · exact affine_hits_residue hk (prime.coprime_iff_not_dvd.mpr
          (fun h => (not_lt_of_ge (Nat.le_of_dvd dp h)) lt)).symm
    have term := term_mem progression ik
    have low := (within term).1
    have high := (within term).2
    have cast0 : (((a + i * d - 1 : ℕ) : ZMod k)) = 0 := by
      rw [Nat.cast_sub low, hit, sub_self]
    obtain ⟨j, eq⟩ := (ZMod.natCast_eq_zero_iff ..).mp cast0
    have shape : 1 + j * k = a + i * d := by rw [Nat.mul_comm k j] at eq; omega
    have jk : j < k := by
      by_contra! bad
      have big := Nat.mul_lt_mul_of_pos_right (show k - 1 < j by omega) prime.pos
      dsimp [N] at high
      omega
    have rem : a + i * d ∈ removed := Finset.mem_map.mpr
      ⟨j, Finset.mem_range.mpr jk, shape⟩
    exact False.elim ((Finset.mem_sdiff.mp (sub term)).2 rem)
  have size : (interval \ removed).card = N - k := by
    rw [Finset.card_sdiff_of_subset hin]
    simp [interval, removed, Nat.card_Icc]
  change N - k ≤ Erdos142.r k N
  rw [← size]
  exact le_extremal Finset.sdiff_subset free

/-- At length three, an extremal set can omit adjacent points. -/
theorem length_three_nonuniform_omissions :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 6 ∧ (A : Set ℕ).IsAPOfLengthFree 3 ∧
      A.card = Erdos142.r 3 6 ∧ ∃ x ∈ Finset.Icc 1 6 \ A, ∃ y ∈ Finset.Icc 1 6 \ A,
        ¬ x ≡ y [MOD 3] := by
  let A : Finset ℕ := {1,2,5,6}
  have valid : (A : Set ℕ).IsAPOfLengthFree 3 := by
    intro P sub ap
    obtain ⟨a,d,progression⟩ := ap
    have within : P ⊆ Set.Icc (1 : ℕ) 6 := by
      intro x hx
      exact Finset.mem_Icc.mp ((show A ⊆ Finset.Icc 1 6 by decide) (sub hx))
    obtain ⟨dp, start, finish⟩ := step_bounds (k := 3) (by decide) progression within
    have first := sub (term_mem progression (i := 0) (by decide))
    have middle := sub (term_mem progression (i := 1) (by decide))
    have last := sub (term_mem progression (i := 2) (by decide))
    simp [A, two_mul] at first middle last
    norm_num [two_mul] at finish
    omega
  refine ⟨A, by decide, valid, ?_, 3, by decide, 4, by decide, by decide⟩
  rw [prime_length Nat.prime_three (by decide : 6 ≤ 3*(3-1))]
  decide

/-- At equality, every aligned block of d rows contains exactly d omissions. -/
theorem aligned_holes {k t b d : ℕ} {A : Finset ℕ} (hk : 2 ≤ k) (span : b+d ≤ t)
    (free : (A : Set ℕ).IsAPOfLengthFree (k : ℕ∞))
    (total : ((Finset.Icc 1 (t*k)) \ A).card=t) :
    ((Finset.Icc (b*k+1) ((b+d)*k)) \ A).card=d := by
  classical
  let left := Finset.Icc 1 (b*k) \ A
  let middle := Finset.Icc (b*k+1) ((b+d)*k) \ A
  let right := Finset.Icc ((b+d)*k+1) (t*k) \ A
  have kp : 0<k := by omega
  have lowerL : b ≤ left.card := by
    have h := missing_blocks (a := 0) (N := b*k) hk free
    simpa [left, Nat.mul_div_cancel _ kp] using h
  have lowerM : d ≤ middle.card := by
    have h := missing_blocks (a := b*k) (N := d*k) hk free
    rw [Nat.mul_div_cancel _ kp, ← Nat.add_mul] at h
    exact h
  have lowerR : t-(b+d) ≤ right.card := by
    have h := missing_blocks (a := (b+d)*k) (N := (t-(b+d))*k) hk free
    rw [Nat.mul_div_cancel _ kp, ← Nat.add_mul, Nat.add_sub_of_le span] at h
    exact h
  have lr : b*k ≤ (b+d)*k := Nat.mul_le_mul_right k (by omega)
  have rt : (b+d)*k ≤ t*k := Nat.mul_le_mul_right k span
  have lmDisj : Disjoint left middle := by
    apply Finset.disjoint_left.mpr
    intro x xl xm
    have l := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp xl).1).2
    have m := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp xm).1).1
    omega
  have rDisj : Disjoint (left ∪ middle) right := by
    apply Finset.disjoint_left.mpr
    intro x xu xr
    have high := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp xr).1).1
    rcases Finset.mem_union.mp xu with xl | xm
    · have low := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp xl).1).2
      omega
    · have low := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp xm).1).2
      omega
  have sub : (left∪middle)∪right ⊆ Finset.Icc 1 (t*k) \ A := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | hr
    · rcases Finset.mem_union.mp h with hl | hm
      · obtain ⟨⟨l,u⟩,no⟩ := (Finset.mem_sdiff.mp hl).imp Finset.mem_Icc.mp id
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨l,by omega⟩,no⟩
      · obtain ⟨⟨l,u⟩,no⟩ := (Finset.mem_sdiff.mp hm).imp Finset.mem_Icc.mp id
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,no⟩
    · obtain ⟨⟨l,u⟩,no⟩ := (Finset.mem_sdiff.mp hr).imp Finset.mem_Icc.mp id
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,u⟩,no⟩
  have cap := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint rDisj, Finset.card_union_of_disjoint lmDisj, total] at cap
  change middle.card=d
  omega

private theorem unique_omission {S : Finset ℕ} (size : S.card=1) {x y : ℕ}
    (X : x∈S) (Y : y∈S) : x=y := by
  obtain ⟨a, eq⟩ := Finset.card_eq_one.mp size
  rw [eq] at X Y
  exact (Finset.mem_singleton.mp X).trans (Finset.mem_singleton.mp Y).symm

private theorem adjacent_gap_not_dvd {k t j x y d : ℕ} {A : Finset ℕ}
    (hk : 2 ≤ k) (hd : 2 ≤ d) (dt : d ≤ t) (rows : j+2 ≤ t)
    (free : (A : Set ℕ).IsAPOfLengthFree (k : ℕ∞))
    (total : ((Finset.Icc 1 (t*k)) \ A).card=t)
    (hx : x ∈ Finset.Icc (j*k+1) ((j+1)*k) \ A)
    (hy : y ∈ Finset.Icc ((j+1)*k+1) ((j+2)*k) \ A) :
    ¬ d ∣ y-x := by
  intro div
  obtain ⟨⟨xl,xh⟩,xa⟩ := (Finset.mem_sdiff.mp hx).imp Finset.mem_Icc.mp id
  obtain ⟨⟨yl,yh⟩,ya⟩ := (Finset.mem_sdiff.mp hy).imp Finset.mem_Icc.mp id
  have xy : x<y := by omega
  let b := min j (t-d)
  have bj : b ≤ j := min_le_left .. 
  have clip : b+d ≤ t := by
    have := min_le_right j (t-d)
    dsimp [b]
    omega
  have reach : j+2 ≤ b+d := by
    dsimp [b]
    by_cases yes : j ≤ t-d
    · rw [min_eq_left yes]; omega
    · rw [min_eq_right (by omega)]; omega
  let a := b*k+1
  have end_eq : a+k*d-1=(b+d)*k := by
    dsimp [a]
    rw [Nat.add_mul, Nat.mul_comm d k]
    omega
  have count : ((Finset.Icc a (a+k*d-1)) \ A).card=d := by
    rw [end_eq]
    exact aligned_holes hk clip free total
  have lower := Nat.mul_le_mul_right k bj
  have upper := Nat.mul_le_mul_right k reach
  have xlow : a ≤ x := by dsimp [a]; omega
  have X : x∈Finset.Icc a (a+k*d-1) \ A := by
    rw [end_eq]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨xlow,by omega⟩,xa⟩
  have Y : y∈Finset.Icc a (a+k*d-1) \ A := by
    rw [end_eq]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,ya⟩
  have ed : y-a-(x-a)=y-x := by omega
  have same : (x-a)%d=(y-a)%d :=
    (Nat.modEq_iff_dvd' (show x-a ≤ y-a by omega)).mpr (by rwa [ed])
  exact (ne_of_lt xy) (Erdos142ResiduePacking.exact_omissions_injective hk (by omega) free count X Y same)

/-- At the packing bound two adjacent omissions can be one unit apart or a full row apart. -/
theorem adjacent_gap {k t j x y : ℕ} {A : Finset ℕ} (hk : 2 ≤ k)
    (enough : k-1 ≤ t) (rows : j+2 ≤ t)
    (free : (A : Set ℕ).IsAPOfLengthFree (k : ℕ∞))
    (total : ((Finset.Icc 1 (t*k)) \ A).card=t)
    (hx : x ∈ Finset.Icc (j*k+1) ((j+1)*k) \ A)
    (hy : y ∈ Finset.Icc ((j+1)*k+1) ((j+2)*k) \ A) :
    y-x=1 ∨ y-x=k := by
  classical
  have kp : 0<k := by omega
  obtain ⟨⟨xl,xh⟩,xa⟩ := (Finset.mem_sdiff.mp hx).imp Finset.mem_Icc.mp id
  obtain ⟨⟨yl,yh⟩,ya⟩ := (Finset.mem_sdiff.mp hy).imp Finset.mem_Icc.mp id
  have xy : x<y := by omega
  have gap : y-x ≤ k := by
    by_contra! large
    have omitted := missing_blocks (a := x) (N := k) hk free
    rw [Nat.div_self kp] at omitted
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < _ from omitted)
    obtain ⟨⟨wl,wh⟩,wa⟩ := (Finset.mem_sdiff.mp hw).imp Finset.mem_Icc.mp id
    by_cases low : w ≤ (j+1)*k
    · have size := aligned_holes (b := j) (d := 1) hk (by omega) free total
      have same := unique_omission size hx (Finset.mem_sdiff.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega,low⟩,wa⟩)
      omega
    · have size := aligned_holes (b := j+1) (d := 1) hk (by omega) free total
      have still : w ≤ (j+2)*k := by omega
      have same := unique_omission size hy (Finset.mem_sdiff.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega,still⟩,wa⟩)
      omega
  let d := y-x
  change d=1 ∨ d=k
  by_cases one : d=1
  · exact Or.inl one
  right
  by_contra different
  have dd : d<k := by change d ≤ k at gap; omega
  have d2 : 2 ≤ d := by dsimp [d] at one ⊢; omega
  have dt : d ≤ t := by omega
  exact (adjacent_gap_not_dvd hk d2 dt rows free total hx hy) (dvd_refl d)


private theorem enough_rows_forbid_divisor {k t d : ℕ} {A : Finset ℕ} (hk : 2 ≤ k)
    (ht : k-1 ≤ t) (three : 3 ≤ t) (hd : 2 ≤ d) (dt : d ≤ t) (dk : d ∣ k)
    (free : (A : Set ℕ).IsAPOfLengthFree (k : ℕ∞)) :
    ((Finset.Icc 1 (t*k)) \ A).card ≠ t := by
  intro total
  have row (j : ℕ) (hj : j+1 ≤ t) : ∃ x, x∈Finset.Icc (j*k+1) ((j+1)*k) \ A := by
    have size := aligned_holes (b:=j) (d:=1) hk hj free total
    exact Finset.card_pos.mp (by rw [size]; decide)
  obtain ⟨a,ha⟩ := row 0 (by omega)
  obtain ⟨b,hb⟩ := row 1 (by omega)
  obtain ⟨c,hc⟩ := row 2 (by omega)
  have g1 := adjacent_gap hk ht (j:=0) (by omega) free total ha hb
  have g2 := adjacent_gap hk ht (j:=1) (by omega) free total hb hc
  have h1 := adjacent_gap_not_dvd hk hd dt (j:=0) (by omega) free total ha hb
  have h2 := adjacent_gap_not_dvd hk hd dt (j:=1) (by omega) free total hb hc
  have first := g1.resolve_right (fun e => h1 (e.symm ▸ dk))
  have second := g2.resolve_right (fun e => h2 (e.symm ▸ dk))
  have ua := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp ha).1).2
  have lb := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hb).1).1
  have lc := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hc).1).1
  simp only [zero_add,one_mul] at ua lb
  omega

/-- A divisor of the progression length rules out equality once the interval has enough rows. -/
theorem strict_of_divisor {k t d : ℕ} (hk : 2 ≤ k) (ht : k-1 ≤ t) (three : 3 ≤ t)
    (hd : 2 ≤ d) (dt : d ≤ t) (dk : d ∣ k) :
    Erdos142.r k (t*k) < t*k-t := by
  have kp : 0<k := by omega
  have growth := Nat.mul_le_mul_left t hk
  have size : t<t*k := by omega
  have enough : Erdos142.r k (t*k) ≤ t*k-t-1 := by
    apply extremal_le hk
    intro A sub free
    have lower := missing_blocks (a:=0) (N:=t*k) hk free
    simp only [Nat.mul_div_cancel _ kp,zero_add] at lower
    have ne := enough_rows_forbid_divisor hk ht three hd dt dk free
    rw [Finset.card_sdiff_of_subset sub,Nat.card_Icc] at lower ne
    simp only [Nat.add_sub_cancel] at lower ne
    omega
  omega

/-- The simple block bound at k(k-1) is strict for every composite length. -/
theorem composite_length_strict {k : ℕ} (hk : 2 ≤ k) (comp : ¬k.Prime) :
    Erdos142.r k (k*(k-1)) < k*(k-1)-(k-1) := by
  have k4 : 4 ≤ k := by
    by_contra! small
    interval_cases k <;> norm_num at comp
  obtain ⟨d,div,d2,dl⟩ := Nat.exists_dvd_of_not_prime2 hk comp
  rw [Nat.mul_comm k (k-1)]
  exact strict_of_divisor (t:=k-1) hk le_rfl (by omega) d2 (by omega) div

/-- Equality in the block bound at k(k-1) characterizes prime length. -/
theorem full_rows_equality_iff_prime {k : ℕ} (hk : 2 ≤ k) :
    Erdos142.r k (k*(k-1)) = k*(k-1)-(k-1) ↔ k.Prime := by
  constructor
  · intro eq
    by_contra comp
    have lt := composite_length_strict hk comp
    omega
  · intro prime
    rw [prime_length prime le_rfl,Nat.mul_comm k (k-1),Nat.mul_div_cancel _ prime.pos]

end Erdos142FinitePacking

#print axioms Erdos142FinitePacking.block_upper
#print axioms Erdos142FinitePacking.exact_of_coprime_steps
#print axioms Erdos142FinitePacking.prime_length
#print axioms Erdos142FinitePacking.extra_omission
#print axioms Erdos142FinitePacking.prime_first_gap
#print axioms Erdos142FinitePacking.ordered_column_omissions
#print axioms Erdos142FinitePacking.length_three_nonuniform_omissions
#print axioms Erdos142FinitePacking.aligned_holes
#print axioms Erdos142FinitePacking.adjacent_gap
#print axioms Erdos142FinitePacking.strict_of_divisor
#print axioms Erdos142FinitePacking.composite_length_strict
#print axioms Erdos142FinitePacking.full_rows_equality_iff_prime
