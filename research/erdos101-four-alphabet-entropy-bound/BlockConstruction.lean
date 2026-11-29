import ParametrizedLines
import Mathlib.Data.Fintype.BigOperators

/-! A family with order n^(4/3) actual marked lines in an equally spaced grid. -/

namespace Erdos101FourAlphabet.BlockConstruction

open Erdos101FourAlphabet
open scoped BigOperators Classical

abbrev Coord (m : ℕ) := Fin 4 × Fin m
abbrev Mask (m : ℕ) := Coord m → Bool

def codebook (m : ℕ) (j : Fin 4) : Finset (Coord m → Fin 4) :=
  Fintype.piFinset (fun c => {j, c.1})

theorem codebook_card (m : ℕ) (j : Fin 4) : (codebook m j).card = 2^(3*m) := by
  classical
  let b (i : Fin 4) : ℕ := if i=j then 1 else 2^m
  have card (i : Fin 4) :
      ({j, i} : Finset (Fin 4)).card = if i=j then 1 else 2 := by
    by_cases h : i=j
    · subst i
      simp
    · have fresh : j ∉ ({i} : Finset (Fin 4)) := by simpa using Ne.symm h
      simp [h, Finset.card_insert_of_notMem fresh]
  have row (i : Fin 4) : (∏ k : Fin m, ({j, (i,k).1} : Finset (Fin 4)).card) = b i := by
    change (∏ _k : Fin m, ({j,i} : Finset (Fin 4)).card) = b i
    simp only [Fin.prod_const, card]
    by_cases h : i=j <;> simp [b,h]
  unfold codebook
  rw [Fintype.card_piFinset, Fintype.prod_prod_type]
  simp_rw [row]
  rw [← Finset.prod_erase_mul Finset.univ b (Finset.mem_univ j)]
  have gone : (Finset.univ.erase j : Finset (Fin 4)).card = 3 := by simp
  have other : (∏ i ∈ Finset.univ.erase j, b i) = 2^(m*3) := by
    calc
      _ = ∏ _i ∈ Finset.univ.erase j, 2^m := by
        refine Finset.prod_congr rfl fun i hi => ?_
        simp [b,(Finset.mem_erase.mp hi).1]
      _ = _ := by rw [Finset.prod_const, gone, pow_mul]
  rw [other, show b j=1 by simp [b], mul_one, mul_comm m 3]

def gridPoint {m : ℕ} (x : Coord m → Fin 4) (c : Coord m) : ℝ := x c |>.val

def base {m : ℕ} (w : Mask m) (c : Coord m) : ℝ := if w c then 0 else c.1.val

def direction {m : ℕ} (w : Mask m) (c : Coord m) : ℝ := if w c then 1 else 0

def blockLine {m : ℕ} (w : Mask m) : Set (Coord m → ℝ) := Set.range (pointAt (base w) (direction w))

def mark {m : ℕ} (w : Mask m) (j : Fin 4) (c : Coord m) : Fin 4 := if w c then j else c.1

private lemma mark_in_book {m : ℕ} (w : Mask m) (j : Fin 4) : mark w j ∈ codebook m j := by
  apply Fintype.mem_piFinset.mpr
  intro c
  cases hw : w c <;> simp [mark,hw]

private lemma point_of_mark {m : ℕ} (w : Mask m) (j : Fin 4) :
    pointAt (base w) (direction w) (j.val : ℝ) = gridPoint (mark w j) := by
  funext c
  cases hw : w c <;> simp [pointAt,base,direction,gridPoint,mark,hw]

private lemma preserves_active {m : ℕ} {w v : Mask m} (eq : blockLine w = blockLine v)
    {c : Coord m} (active : w c = true) : v c = true := by
  cases h : v c
  · have restricted (t : ℝ) : t = (c.1.val : ℝ) := by
      have mem : pointAt (base w) (direction w) t ∈ blockLine w := ⟨t,rfl⟩
      rw [eq] at mem
      obtain ⟨u,hu⟩ := mem
      have coord := congrFun hu c
      simpa [pointAt,base,direction,active,h] using coord.symm
    linarith only [restricted 0,restricted 1]
  · rfl

theorem line_injective (m : ℕ) : Function.Injective (blockLine (m := m)) := by
  intro w v eq
  funext c
  cases hw : w c <;> cases hv : v c
  · rfl
  · have := preserves_active eq.symm hv
    simp [hw] at this
  · have := preserves_active eq hw
    simp [hv] at this
  · rfl

/-- For every block size, a four-value grid with at least 2^(4m)-1 marked lines
and at most 4*2^(3m) points. -/
theorem grid_lower_bound (m : ℕ) :
    ∃ (S : Finset (Coord m → ℝ)) (T : Finset (Set (Coord m → ℝ))),
      S.card ≤ 4*2^(3*m) ∧ T.card = 2^(4*m)-1 ∧
      (∀ c, (S.image (fun x => x c)).card ≤ 4) ∧
      (∀ L∈T, ∃ a v : Coord m → ℝ, v ≠ 0 ∧ L=Set.range (pointAt a v)) ∧
      (∀ L∈T, 4 ≤ (S.filter (fun p => p∈L)).card) := by
  classical
  let S := Finset.univ.biUnion (fun j : Fin 4 => (codebook m j).image gridPoint)
  let masks := (Finset.univ : Finset (Mask m)).erase (fun _ => false)
  let T := masks.image blockLine
  have cardS : S.card ≤ 4*2^(3*m) := by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _j : Fin 4, 2^(3*m) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← codebook_card m j]
        exact Finset.card_image_le
      _ = _ := by simp
  have cardT : T.card = 2^(4*m)-1 := by
    rw [Finset.card_image_of_injective _ (line_injective m)]
    simp [masks]
  have grid (c : Coord m) : (S.image (fun x => x c)).card ≤ 4 := by
    let A := Finset.univ.image (fun x : Fin 4 => (x.val : ℝ))
    have sub : (S.image (fun x => x c)) ⊆ A := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_image_of_mem _ (Finset.mem_univ (w c))
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans_eq (by simp))
  have active (w : Mask m) (hw : w∈masks) : ∃ c, w c = true := by
    by_contra! zero
    have eq : w = (fun _ => false) := funext (fun c => Bool.eq_false_of_not_eq_true (zero c))
    exact (Finset.mem_erase.mp hw).1 eq
  refine ⟨S,T,cardS,cardT,grid,?_,?_⟩
  · intro L hm
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨c,hc⟩ := active w hw
    refine ⟨base w,direction w,?_,rfl⟩
    intro zero
    have coordinate := congrFun zero c
    simp [direction,hc] at coordinate
  · intro L hm
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨c,hc⟩ := active w hw
    let markAt (j : Fin 4) := pointAt (base w) (direction w) (j.val : ℝ)
    have into : Set.MapsTo markAt ↑(Finset.univ : Finset (Fin 4))
        ↑(S.filter (fun p => p∈blockLine w)) := by
      intro j _
      refine Finset.mem_filter.mpr ⟨?_,⟨(j.val : ℝ),rfl⟩⟩
      change pointAt (base w) (direction w) (j.val : ℝ) ∈ S
      rw [point_of_mark]
      apply Finset.mem_biUnion.mpr
      exact ⟨j,Finset.mem_univ j,Finset.mem_image_of_mem _ (mark_in_book w j)⟩
    have inj : Function.Injective markAt := by
      intro a b eq
      have coordinate := congrFun eq c
      change pointAt (base w) (direction w) (a.val : ℝ) c =
        pointAt (base w) (direction w) (b.val : ℝ) c at coordinate
      simp [pointAt,base,direction,hc] at coordinate
      exact Fin.ext coordinate
    simpa using Finset.card_le_card_of_injOn markAt into inj.injOn

end Erdos101FourAlphabet.BlockConstruction

#print axioms Erdos101FourAlphabet.BlockConstruction.codebook_card
#print axioms Erdos101FourAlphabet.BlockConstruction.line_injective
#print axioms Erdos101FourAlphabet.BlockConstruction.grid_lower_bound
