import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! Integer intercept strips with a full segment on every line. -/

namespace Erdos101DualStrips

open Finset

def slopes : Finset ℤ := Icc 0 3

def stripWidth (m : ℕ) (s : ℤ) : ℤ := (20+s^2)*(4*(m:ℤ))

def rawLines (m : ℕ) : Finset (ℤ × ℤ) :=
  slopes.biUnion fun s =>
    (Icc (-(stripWidth m s)) (stripWidth m s)).image (fun b => (s,b))

theorem raw_line_mem {m : ℕ} {s b : ℤ} :
    (s,b) ∈ rawLines m ↔ s ∈ slopes ∧ -(stripWidth m s) ≤ b ∧ b ≤ stripWidth m s := by
  constructor
  · intro h
    obtain ⟨t,ht,him⟩ := mem_biUnion.mp h
    obtain ⟨a,ha,he⟩ := mem_image.mp him
    cases he
    exact ⟨ht, mem_Icc.mp ha⟩
  · rintro ⟨hs,h⟩
    exact mem_biUnion.mpr ⟨s,hs,mem_image.mpr ⟨b,mem_Icc.mpr h,rfl⟩⟩

theorem slopes_card : slopes.card = 4 := by
  rw [slopes, Int.card_Icc]
  decide

private theorem strip_width_le {m : ℕ} {s : ℤ} (hs : s∈slopes) :
    stripWidth m s ≤ 116*(m:ℤ) := by
  obtain ⟨h0,h3⟩ := mem_Icc.mp hs
  have hm : 0 ≤ (m:ℤ) := Int.natCast_nonneg _
  interval_cases s <;> norm_num [stripWidth] <;> omega

theorem raw_lines_card_le {m : ℕ} (hm : 0 < m) : (rawLines m).card ≤ 1000*m := by
  have hM : 1 ≤ (m:ℤ) := by exact_mod_cast hm
  calc
    _ ≤ ∑ s ∈ slopes, ((Icc (-(stripWidth m s)) (stripWidth m s)).image
        (fun b => (s,b))).card := card_biUnion_le
    _ ≤ ∑ _s ∈ slopes, (233*m) := by
      apply sum_le_sum
      intro s hs
      refine card_image_le.trans ?_
      rw [Int.card_Icc]
      have hW := strip_width_le (m := m) hs
      omega
    _ ≤ 1000*m := by simp only [sum_const, slopes_card, nsmul_eq_mul]; omega

theorem raw_lines_card_ge (m : ℕ) : m ≤ (rawLines m).card := by
  rw [← card_range (n := m)]
  apply card_le_card_of_injOn (fun i : ℕ => ((0:ℤ),(i:ℤ)))
  · intro i hi
    have hI : (i:ℤ) < (m:ℤ) := by exact_mod_cast mem_range.mp hi
    refine raw_line_mem.mpr ⟨by decide, ?_, ?_⟩
    · simp [stripWidth]
      omega
    · simp [stripWidth]
      omega
  · intro i _ j _ h
    have hInt := congrArg Prod.snd h
    change (i:ℤ)=(j:ℤ) at hInt
    exact_mod_cast hInt

def sampleX (m : ℕ) (a : ℤ × ℤ) : ℤ :=
  if 0 ≤ a.2 then -2*a.1*(4*(m:ℤ)) else 2*a.1*(4*(m:ℤ))

def samplePoint (m : ℕ) (a : ℤ × ℤ) (i : ℕ) : ℤ × ℤ :=
  let x := sampleX m a+(i:ℤ)
  (x,a.1*x+a.2)

def gridPoint (ij : ℕ × ℕ) : ℤ × ℤ := ((ij.1:ℤ),(ij.2:ℤ))

def rawPoints (m : ℕ) : Finset (ℤ × ℤ) :=
  ((range m ×ˢ range m).image gridPoint) ∪
    ((rawLines m ×ˢ range m).image fun ai => samplePoint m ai.1 ai.2)

def goodPoint (m : ℕ) (p : ℤ × ℤ) : Prop :=
  ∀ s ∈ slopes, -(stripWidth m s) ≤ p.2-s*p.1 ∧ p.2-s*p.1 ≤ stripWidth m s

private theorem grid_good {m i j : ℕ} (hi : i∈range m) (hj : j∈range m) :
    goodPoint m (gridPoint (i,j)) := by
  have hI : (i:ℤ) < m := by exact_mod_cast mem_range.mp hi
  have hJ : (j:ℤ) < m := by exact_mod_cast mem_range.mp hj
  intro s hs
  obtain ⟨h0,h3⟩ := mem_Icc.mp hs
  interval_cases s <;> norm_num [gridPoint, stripWidth] <;> constructor <;> omega

set_option maxHeartbeats 1800000 in
theorem sample_good {m i : ℕ} {a : ℤ × ℤ} (ha : a∈rawLines m) (hi : i∈range m) :
    goodPoint m (samplePoint m a i) := by
  obtain ⟨s,b⟩ := a
  obtain ⟨hs, hbl, hbu⟩ := raw_line_mem.mp ha
  obtain ⟨hs0,hs3⟩ := mem_Icc.mp hs
  have hI : (i:ℤ) < m := by exact_mod_cast mem_range.mp hi
  intro t ht
  obtain ⟨ht0,ht3⟩ := mem_Icc.mp ht
  interval_cases s <;> interval_cases t <;>
    norm_num [samplePoint, sampleX, stripWidth] at * <;>
    (try split_ifs) <;> constructor <;> omega

theorem raw_point_good {m : ℕ} {p : ℤ × ℤ} (hp : p∈rawPoints m) : goodPoint m p := by
  rcases mem_union.mp hp with h | h
  · obtain ⟨⟨i,j⟩,hPair,rfl⟩ := mem_image.mp h
    obtain ⟨hi,hj⟩ := mem_product.mp hPair
    exact grid_good hi hj
  · obtain ⟨⟨a,i⟩,hPair,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hi⟩ := mem_product.mp hPair
    exact sample_good ha hi

theorem raw_points_card_ge (m : ℕ) : m^2 ≤ (rawPoints m).card := by
  have hGrid : ((range m ×ˢ range m).image gridPoint).card = m^2 := by
    rw [card_image_of_injective _ ?_,card_product,card_range,pow_two]
    intro x y he
    apply Prod.ext
    · have h := congrArg Prod.fst he
      change (x.1:ℤ)=(y.1:ℤ) at h
      exact_mod_cast h
    · have h := congrArg Prod.snd he
      change (x.2:ℤ)=(y.2:ℤ) at h
      exact_mod_cast h
  rw [←hGrid]
  exact card_le_card subset_union_left

theorem sample_first_injective (m : ℕ) (a : ℤ × ℤ) :
    Function.Injective (fun i : ℕ => (samplePoint m a i).1) := by
  intro i j h
  change sampleX m a+(i:ℤ) = sampleX m a+(j:ℤ) at h
  omega

theorem sample_in_raw_points {m i : ℕ} {a : ℤ × ℤ} (ha : a∈rawLines m) (hi : i∈range m) :
    samplePoint m a i ∈ rawPoints m :=
  mem_union_right _ (mem_image.mpr ⟨(a,i),mem_product.mpr ⟨ha,hi⟩,rfl⟩)

#print axioms raw_lines_card_le
#print axioms sample_good
#print axioms raw_points_card_ge

end Erdos101DualStrips
