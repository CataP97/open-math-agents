import ColorPairAccounting

/-! A sharp colored block design and its finite-field enlargements. -/

namespace Erdos101ColorPairs

open Finset

abbrev BasePoint := Fin 3 × Fin 5

def basePoint (index : BasePoint) : Fin 4 → BasePoint :=
  ![(index.1,index.2), (index.1,index.2+1),
    (index.1+1,index.2+2), (index.1+2,index.2+2)]

def baseBlock (index : BasePoint) : Finset BasePoint := univ.image (basePoint index)

set_option maxRecDepth 20000 in
lemma base_injective : ∀ i : BasePoint, Function.Injective (basePoint i) := by decide +kernel

set_option maxRecDepth 20000 in
lemma base_colors : ∀ i : BasePoint, ∀ color : Fin 3, ∃ j : Fin 4, (basePoint i j).1 = color := by
  decide +kernel

set_option maxRecDepth 20000 in
lemma base_intersection : ∀ i j : BasePoint, i ≠ j →
    ((baseBlock i) ∩ (baseBlock j)).card ≤ 1 := by decide +kernel

private lemma same_base {i j x y : BasePoint} (ne : x ≠ y)
    (xi : x ∈ baseBlock i) (yi : y ∈ baseBlock i) (xj : x ∈ baseBlock j)
    (yj : y ∈ baseBlock j) : i = j := by
  by_contra different
  have sub : ({x,y} : Finset BasePoint) ⊆ baseBlock i ∩ baseBlock j :=
    insert_subset (mem_inter.mpr ⟨xi,xj⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨yi,yj⟩))
  have impossible := (card_le_card sub).trans (base_intersection i j different)
  rw [card_pair ne] at impossible
  omega

variable {F : Type*} [Field F]

def coordinate (u v : F) : Fin 4 → F := ![u, v, u+v, u+2*v]

private lemma two_coordinates (two : (2 : F) ≠ 0) {u v x y : F} {i j : Fin 4} (ne : i ≠ j)
    (hi : coordinate u v i = coordinate x y i)
    (hj : coordinate u v j = coordinate x y j) : u = x ∧ v = y := by
  fin_cases i <;> fin_cases j <;> simp [coordinate] at ne hi hj ⊢
  all_goals
    constructor
    all_goals first
      | assumption
      | linear_combination hi-hj
      | linear_combination hj-hi
      | linear_combination hi-2*hj
      | linear_combination hj-2*hi
      | linear_combination 2*hi-hj
      | linear_combination 2*hj-hi
      | exact mul_left_cancel₀ two (show (2 : F)*v = 2*y by
          first | linear_combination hi-hj | linear_combination hj-hi)

abbrev LiftedPoint (F : Type*) := BasePoint × F

abbrev LiftedIndex (F : Type*) := BasePoint × (F × F)

variable [DecidableEq F]

def liftedPoint (index : LiftedIndex F) (slot : Fin 4) : LiftedPoint F :=
  (basePoint index.1 slot, coordinate index.2.1 index.2.2 slot)

def liftedBlock (index : LiftedIndex F) : Finset (LiftedPoint F) := univ.image (liftedPoint index)

theorem lifted_four (index : LiftedIndex F) : (liftedBlock index).card = 4 := by
  rw [liftedBlock, card_image_of_injective _ (fun _ _ eq => base_injective index.1 (congrArg Prod.fst eq))]
  simp

theorem lifted_colors (index : LiftedIndex F) (color : Fin 3) :
    ∃ p ∈ liftedBlock index, p.1.1 = color := by
  obtain ⟨slot, h⟩ := base_colors index.1 color
  exact ⟨liftedPoint index slot, mem_image.mpr ⟨slot, mem_univ _, rfl⟩, h⟩

/-- Distinct lifted blocks share at most one vertex. -/
theorem lifted_pair_unique (two : (2 : F) ≠ 0) {i j : LiftedIndex F} {x y : LiftedPoint F}
    (ne : x ≠ y) (xi : x ∈ liftedBlock i) (yi : y ∈ liftedBlock i)
    (xj : x ∈ liftedBlock j) (yj : y ∈ liftedBlock j) : i = j := by
  obtain ⟨a, _, xa⟩ := mem_image.mp xi
  obtain ⟨b, _, yb⟩ := mem_image.mp yi
  obtain ⟨c, _, xc⟩ := mem_image.mp xj
  obtain ⟨d, _, yd⟩ := mem_image.mp yj
  have slots : a ≠ b := by
    intro eq
    rw [← eq] at yb
    exact ne (xa.symm.trans yb)
  have bases : x.1 ≠ y.1 := by
    intro eq
    exact slots (base_injective i.1 ((congrArg Prod.fst xa).trans
      (eq.trans (congrArg Prod.fst yb).symm)))
  have same := same_base bases
    (mem_image.mpr ⟨a, mem_univ _, congrArg Prod.fst xa⟩)
    (mem_image.mpr ⟨b, mem_univ _, congrArg Prod.fst yb⟩)
    (mem_image.mpr ⟨c, mem_univ _, congrArg Prod.fst xc⟩)
    (mem_image.mpr ⟨d, mem_univ _, congrArg Prod.fst yd⟩)
  have xBase : basePoint j.1 c = x.1 := congrArg Prod.fst xc
  have yBase : basePoint j.1 d = y.1 := congrArg Prod.fst yd
  have ac : a = c := base_injective i.1 ((congrArg Prod.fst xa).trans (by
    rw [same]
    exact xBase.symm))
  have bd : b = d := base_injective i.1 ((congrArg Prod.fst yb).trans (by
    rw [same]
    exact yBase.symm))
  rw [← ac] at xc
  rw [← bd] at yd
  obtain ⟨first, second⟩ := two_coordinates two slots
    ((congrArg Prod.snd xa).trans (congrArg Prod.snd xc).symm)
    ((congrArg Prod.snd yb).trans (congrArg Prod.snd yd).symm)
  exact Prod.ext same (Prod.ext first second)

/-- The pair budget is attained over every finite field of odd characteristic. -/
theorem sharp_finite_fields [Fintype F] (two : (2 : F) ≠ 0) :
    let points : Finset (LiftedPoint F) := univ
    let blocks : Finset (LiftedIndex F) := univ
    15*blocks.card = points.card^2 ∧
    (∀ i ∈ blocks, liftedBlock i ⊆ points ∧ (liftedBlock i).card = 4 ∧
      ∀ c : Fin 3, ∃ x ∈ liftedBlock i, x.1.1 = c) ∧
    ∀ i ∈ blocks, ∀ j ∈ blocks, ∀ x y : LiftedPoint F, x ≠ y →
      x ∈ liftedBlock i → y ∈ liftedBlock i → x ∈ liftedBlock j → y ∈ liftedBlock j → i = j := by
  refine ⟨?_, fun i _ => ⟨subset_univ _, lifted_four i, lifted_colors i⟩,
    fun i _ j _ x y ne xi yi xj yj => lifted_pair_unique two ne xi yi xj yj⟩
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
  ring

end Erdos101ColorPairs

#print axioms Erdos101ColorPairs.base_intersection
#print axioms Erdos101ColorPairs.lifted_pair_unique
#print axioms Erdos101ColorPairs.sharp_finite_fields
