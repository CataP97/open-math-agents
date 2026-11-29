import IntegerStrips
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fourfold concurrence and minimum degree in the four-strip arrangement. -/

namespace Erdos101DualStrips

open Finset
open scoped Classical

noncomputable def asLine (a : ℤ × ℤ) : Fin 2 → ℝ := ![(a.1:ℝ),-(a.2:ℝ)]
noncomputable def asPoint (p : ℤ × ℤ) : Fin 2 → ℝ := ![(p.1:ℝ),(p.2:ℝ)]

@[simp] theorem line_zero (a : ℤ × ℤ) : asLine a 0 = (a.1:ℝ) := rfl
@[simp] theorem line_one (a : ℤ × ℤ) : asLine a 1 = -(a.2:ℝ) := rfl
@[simp] theorem point_zero (p : ℤ × ℤ) : asPoint p 0 = (p.1:ℝ) := rfl
@[simp] theorem point_one (p : ℤ × ℤ) : asPoint p 1 = (p.2:ℝ) := rfl

theorem asLine_injective : Function.Injective asLine := by
  intro a b h
  have h0 := congrFun h (0:Fin 2)
  have h1 := congrFun h (1:Fin 2)
  simp only [line_zero, line_one, neg_inj] at h0 h1
  exact Prod.ext (Int.cast_inj.mp h0) (Int.cast_inj.mp h1)

theorem asPoint_injective : Function.Injective asPoint := by
  intro a b h
  have h0 := congrFun h (0:Fin 2)
  have h1 := congrFun h (1:Fin 2)
  simp only [point_zero, point_one] at h0 h1
  exact Prod.ext (Int.cast_inj.mp h0) (Int.cast_inj.mp h1)

noncomputable def lines (m : ℕ) : Finset (Fin 2 → ℝ) := (rawLines m).image asLine
noncomputable def points (m : ℕ) : Finset (Fin 2 → ℝ) := (rawPoints m).image asPoint

def incident (q a : Fin 2 → ℝ) : Prop := q 1 = a 0 * q 0 - a 1

theorem line_card_bounds {m : ℕ} (hm : 0 < m) :
    m ≤ (lines m).card ∧ (lines m).card ≤ 1000*m := by
  rw [lines,card_image_of_injective _ asLine_injective]
  exact ⟨raw_lines_card_ge m,raw_lines_card_le hm⟩

theorem point_card_bound (m : ℕ) : m^2 ≤ (points m).card := by
  rw [points,card_image_of_injective _ asPoint_injective]
  exact raw_points_card_ge m

/-- At a fixed point, the line is uniquely determined by its slope. -/
theorem concurrency_cap (m : ℕ) (q : Fin 2 → ℝ) :
    ((lines m).filter (incident q)).card ≤ 4 := by
  let realSlopes := slopes.image (fun s : ℤ => (s:ℝ))
  have hBound : realSlopes.card ≤ 4 := card_image_le.trans_eq slopes_card
  apply le_trans ?_ hBound
  apply card_le_card_of_injOn (fun a : Fin 2 → ℝ => a 0)
  · intro a ha
    obtain ⟨hA,_⟩ := mem_filter.mp ha
    obtain ⟨⟨s,b⟩,hRaw,rfl⟩ := mem_image.mp hA
    exact mem_image.mpr ⟨s,(raw_line_mem.mp hRaw).1,rfl⟩
  · intro a ha b hb h0
    have hA := (mem_filter.mp ha).2
    have hB := (mem_filter.mp hb).2
    change a 0 = b 0 at h0
    change q 1 = a 0*q 0-a 1 at hA
    change q 1 = b 0*q 0-b 1 at hB
    rw [h0] at hA
    have h1 : a 1 = b 1 := by linarith only [hA,hB]
    funext i
    fin_cases i
    · exact h0
    · exact h1

theorem fourfold_concurrency {m : ℕ} {q : Fin 2 → ℝ} (hq : q ∈ points m) :
    ((lines m).filter (incident q)).card = 4 := by
  apply le_antisymm (concurrency_cap m q)
  obtain ⟨p,hP,rfl⟩ := mem_image.mp hq
  have hGood := raw_point_good hP
  rw [← slopes_card]
  apply card_le_card_of_injOn (fun s : ℤ => asLine (s,p.2-s*p.1))
  · intro s hs
    have hLine := raw_line_mem.mpr ⟨hs,hGood s hs⟩
    refine mem_filter.mpr ⟨mem_image.mpr ⟨_,hLine,rfl⟩,?_⟩
    unfold incident
    simp only [point_one, line_zero, point_zero, line_one, Int.cast_sub, Int.cast_mul]
    ring
  · intro s _ t _ h
    exact congrArg Prod.fst (asLine_injective h)

theorem min_line_degree {m : ℕ} {a : Fin 2 → ℝ} (ha : a∈lines m) :
    m ≤ ((points m).filter (fun q => incident q a)).card := by
  obtain ⟨raw,hRaw,rfl⟩ := mem_image.mp ha
  refine (card_range (n := m)).symm.le.trans ?_
  apply card_le_card_of_injOn (fun i : ℕ => asPoint (samplePoint m raw i))
  · intro i hi
    have hPoint : samplePoint m raw i ∈ rawPoints m := sample_in_raw_points hRaw hi
    have hLift : asPoint (samplePoint m raw i) ∈ points m :=
      mem_image.mpr ⟨samplePoint m raw i, hPoint, rfl⟩
    refine mem_filter.mpr ⟨hLift,?_⟩
    unfold incident
    simp only [point_one, line_zero, point_zero, line_one, samplePoint, Int.cast_add,
      Int.cast_mul, sub_neg_eq_add]
  · intro i _ j _ h
    exact sample_first_injective m raw (congrArg Prod.fst (asPoint_injective h))

#print axioms concurrency_cap
#print axioms fourfold_concurrency
#print axioms min_line_degree

end Erdos101DualStrips
