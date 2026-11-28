import Mathlib
import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite

/-!
# A linear excess over the pair shadow in disjoint-union-free 3-graphs

Complete five-vertex blocks are the starting point of Füredi's Example 1.3
(Combinatorica 4, 1984, 161–168) and the local counterexample in Left to
Solve notes 151608 and 160458. Here a second tripartite table adds edges to
the blocks without adding any new shadow pairs.
-/

namespace Erdos643ShadowGap

private def choices {A F : Type*} [AddGroup F] (f g : A → F) (S : Set F) (a : A) (v : F) : Prop :=
  v = f a ∨ (v = g a ∧ g a - f a ∈ S)

private theorem options_of_ne {A F : Type*} [AddGroup F]
    {f g : A → F} {S : Set F} {a : A} {u v : F}
    (hn : u ≠ v) (hu : choices f g S a u) (hv : choices f g S a v) :
    (f a = u ∧ g a = v ∧ v - u ∈ S) ∨ (f a = v ∧ g a = u ∧ u - v ∈ S) := by
  rcases hu with h | ⟨h, hs⟩ <;> rcases hv with h' | ⟨h', hs'⟩
  · exact (hn (h.trans h'.symm)).elim
  · exact Or.inl ⟨h.symm, h'.symm, by rwa [h, h']⟩
  · exact Or.inr ⟨h'.symm, h.symm, by rwa [h, h']⟩
  · exact (hn (h.trans h'.symm)).elim

/-- Two injectively paired outputs restricted to a skew set of differences
cannot give the same two choices on different inputs. -/
theorem no_rectangle_of_skew {A F : Type*} [AddGroup F]
    {f g : A → F} {S : Set F} (hSkew : ∀ x ∈ S, -x ∉ S)
    (hinj : Function.Injective (fun a => (f a, g a)))
    {a b : A} {u v : F} (hab : a ≠ b) (huv : u ≠ v)
    (haU : choices f g S a u) (haV : choices f g S a v)
    (hbU : choices f g S b u) (hbV : choices f g S b v) : False := by
  rcases options_of_ne huv haU haV with ⟨haf, hag, ha⟩ | ⟨haf, hag, ha⟩ <;>
    rcases options_of_ne huv hbU hbV with ⟨hbf, hbg, hb⟩ | ⟨hbf, hbg, hb⟩
  · exact hab (hinj (Prod.ext (haf.trans hbf.symm) (hag.trans hbg.symm)))
  · exact hSkew _ ha (by simpa only [neg_sub] using hb)
  · exact hSkew _ ha (by simpa only [neg_sub] using hb)
  · exact hab (hinj (Prod.ext (haf.trans hbf.symm) (hag.trans hbg.symm)))

variable {F : Type*} [Field F]

/-- The first family is the addition table. The selected second family has
a nonzero defect in a chosen skew set. -/
def baseEdge (S : Set F) (x y z : F) : Prop :=
  z = x + y ∨ (z = 2 * x + 3 * y ∧ z - x - y ∈ S)

private theorem z_choice {S : Set F} {x y z : F} (h : baseEdge S x y z) :
    choices (fun a : F × F => a.1 + a.2) (fun a => 2 * a.1 + 3 * a.2) S (x, y) z := by
  rcases h with h | ⟨h, hS⟩
  · exact Or.inl h
  · right
    refine ⟨h, ?_⟩
    have hEq : 2 * x + 3 * y - (x + y) = z - x - y := by rw [h]; ring
    rwa [hEq]

private theorem x_choice {S : Set F} (h2 : (2 : F) ≠ 0) {x y z : F} (h : baseEdge S x y z) :
    choices (fun a : F × F => a.2 - a.1) (fun a => (a.2 - 3 * a.1) / 2)
      {d | -d ∈ S} (y, z) x := by
  rcases h with h | ⟨h, hS⟩
  · exact Or.inl (by linear_combination -h)
  · right
    have hEq : x = (z - 3 * y) / 2 := (eq_div_iff h2).mpr (by linear_combination -h)
    refine ⟨hEq, ?_⟩
    change -((z - 3 * y) / 2 - (z - y)) ∈ S
    rw [← hEq, show -(x - (z - y)) = z - x - y by ring]
    exact hS

private theorem y_choice {S : Set F} (h3 : (3 : F) ≠ 0) {x y z : F} (h : baseEdge S x y z) :
    choices (fun a : F × F => a.2 - a.1) (fun a => (a.2 - 2 * a.1) / 3)
      {d | -d ∈ S} (x, z) y := by
  rcases h with h | ⟨h, hS⟩
  · exact Or.inl (by linear_combination -h)
  · right
    have hEq : y = (z - 2 * x) / 3 := (eq_div_iff h3).mpr (by linear_combination -h)
    refine ⟨hEq, ?_⟩
    change -((z - 2 * x) / 3 - (z - x)) ∈ S
    rw [← hEq, show -(y - (z - x)) = z - x - y by ring]
    exact hS

private theorem neg_skew {S : Set F} (h : ∀ x ∈ S, -x ∉ S) :
    ∀ x ∈ {d | -d ∈ S}, -x ∉ {d | -d ∈ S} := by
  intro x hx hnx
  exact h (-x) hx hnx

theorem no_z_rectangle {S : Set F} (hSkew : ∀ x ∈ S, -x ∉ S)
    {x x' y y' z z' : F} (hXY : (x, y) ≠ (x', y')) (hZ : z ≠ z')
    (h₁ : baseEdge S x y z) (h₂ : baseEdge S x y z')
    (h₃ : baseEdge S x' y' z) (h₄ : baseEdge S x' y' z') : False := by
  apply no_rectangle_of_skew hSkew _ hXY hZ (z_choice h₁) (z_choice h₂) (z_choice h₃) (z_choice h₄)
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  obtain ⟨hu, hv⟩ := Prod.mk.inj h
  change a + b = c + d at hu
  change 2 * a + 3 * b = 2 * c + 3 * d at hv
  have hb : b = d := by linear_combination hv - 2 * hu
  have ha : a = c := by linear_combination hu - hb
  exact Prod.ext ha hb

theorem no_x_rectangle {S : Set F} (hSkew : ∀ x ∈ S, -x ∉ S) (h2 : (2 : F) ≠ 0)
    {x x' y y' z z' : F} (hYZ : (y, z) ≠ (y', z')) (hX : x ≠ x')
    (h₁ : baseEdge S x y z) (h₂ : baseEdge S x' y z)
    (h₃ : baseEdge S x y' z') (h₄ : baseEdge S x' y' z') : False := by
  apply no_rectangle_of_skew (neg_skew hSkew) _ hYZ hX
    (x_choice h2 h₁) (x_choice h2 h₂) (x_choice h2 h₃) (x_choice h2 h₄)
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  obtain ⟨hu, hv⟩ := Prod.mk.inj h
  change b - a = d - c at hu
  change (b - 3 * a) / 2 = (d - 3 * c) / 2 at hv
  have hv' := (div_left_inj' h2).mp hv
  have hm : (2 : F) * (a - c) = 0 := by linear_combination hu - hv'
  have ha : a = c := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left h2)
  have hb : b = d := by linear_combination hu + ha
  exact Prod.ext ha hb

theorem no_y_rectangle {S : Set F} (hSkew : ∀ x ∈ S, -x ∉ S) (h3 : (3 : F) ≠ 0)
    {x x' y y' z z' : F} (hXZ : (x, z) ≠ (x', z')) (hY : y ≠ y')
    (h₁ : baseEdge S x y z) (h₂ : baseEdge S x y' z)
    (h₃ : baseEdge S x' y z') (h₄ : baseEdge S x' y' z') : False := by
  apply no_rectangle_of_skew (neg_skew hSkew) _ hXZ hY
    (y_choice h3 h₁) (y_choice h3 h₂) (y_choice h3 h₃) (y_choice h3 h₄)
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  obtain ⟨hu, hv⟩ := Prod.mk.inj h
  change b - a = d - c at hu
  change (b - 2 * a) / 3 = (d - 2 * c) / 3 at hv
  have hv' := (div_left_inj' h3).mp hv
  have ha : a = c := by linear_combination hu - hv'
  have hb : b = d := by linear_combination hu + ha
  exact Prod.ext ha hb

/-- Encode a transversal by its three labelled vertices. -/
def transversal (x : Fin 3 → F) : Finset (Fin 3 × F) :=
  Finset.univ.map ⟨fun i => (i, x i), fun _ _ h => (Prod.mk.inj h).1⟩

omit [Field F] in
@[simp] theorem mem_transversal {x : Fin 3 → F} {i : Fin 3} {v : F} :
    (i, v) ∈ transversal x ↔ v = x i := by
  classical
  unfold transversal
  constructor
  · intro h
    obtain ⟨j, -, hj⟩ := Finset.mem_map.mp h
    obtain ⟨hji, hji'⟩ := Prod.mk.inj hj
    exact hji'.symm.trans (congrArg x hji)
  · intro h
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, Prod.ext rfl h.symm⟩

omit [Field F] in
private theorem edge_ne_of_two_coord_ne {a b : Fin 3 → F} {i j : Fin 3}
    (h : a i ≠ b i) : (a i, a j) ≠ (b i, b j) :=
  fun he => h (Prod.mk.inj he).1

/-- The tripartite family is free of repeated unions of disjoint triples. -/
theorem base_no_repeated_union [DecidableEq F] {S : Set F} (hSkew : ∀ x ∈ S, -x ∉ S)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    {a b c d : Fin 3 → F}
    (ha : baseEdge S (a 0) (a 1) (a 2)) (hb : baseEdge S (b 0) (b 1) (b 2))
    (hc : baseEdge S (c 0) (c 1) (c 2)) (hd : baseEdge S (d 0) (d 1) (d 2))
    (hab : Disjoint (transversal a) (transversal b))
    (hcd : Disjoint (transversal c) (transversal d))
    (heq : transversal a ∪ transversal b = transversal c ∪ transversal d)
    (hac : transversal a ≠ transversal c) (hbc : transversal b ≠ transversal c) : False := by
  classical
  have habi (i : Fin 3) : a i ≠ b i := fun h =>
    (Finset.disjoint_left.mp hab) (show (i, a i) ∈ transversal a by simp)
      (mem_transversal.mpr h)
  have hcdi (i : Fin 3) : c i ≠ d i := fun h =>
    (Finset.disjoint_left.mp hcd) (show (i, c i) ∈ transversal c by simp)
      (mem_transversal.mpr h)
  have hpairs (i : Fin 3) :
      (c i = a i ∧ d i = b i) ∨ (c i = b i ∧ d i = a i) := by
    have hce : (i, c i) ∈ transversal a ∪ transversal b := by
      rw [heq]
      exact Finset.mem_union_left (transversal d) (by simp)
    have hde : (i, d i) ∈ transversal a ∪ transversal b := by
      rw [heq]
      exact Finset.mem_union_right (transversal c) (by simp)
    have hcs : c i = a i ∨ c i = b i := by simpa using hce
    have hds : d i = a i ∨ d i = b i := by simpa using hde
    rcases hcs with hca | hcb <;> rcases hds with hda | hdb
    · exact (hcdi i (hca.trans hda.symm)).elim
    · exact Or.inl ⟨hca, hdb⟩
    · exact Or.inr ⟨hcb, hda⟩
    · exact (hcdi i (hcb.trans hdb.symm)).elim
  have hXY : (a 0, a 1) ≠ (b 0, b 1) := edge_ne_of_two_coord_ne (habi 0)
  have hXZ : (a 0, a 2) ≠ (b 0, b 2) := edge_ne_of_two_coord_ne (habi 0)
  have hYZ : (a 1, a 2) ≠ (b 1, b 2) := edge_ne_of_two_coord_ne (habi 1)
  rcases hpairs 0 with ⟨hc0, hd0⟩ | ⟨hc0, hd0⟩ <;>
    rcases hpairs 1 with ⟨hc1, hd1⟩ | ⟨hc1, hd1⟩ <;>
    rcases hpairs 2 with ⟨hc2, hd2⟩ | ⟨hc2, hd2⟩
  · exact hac (congrArg transversal (funext fun i => by fin_cases i <;> assumption)).symm
  · exact no_z_rectangle hSkew hXY (habi 2) ha
      (by simpa only [hc0, hc1, hc2] using hc)
      (by simpa only [hd0, hd1, hd2] using hd) hb
  · exact no_y_rectangle hSkew h3 hXZ (habi 1) ha
      (by simpa only [hc0, hc1, hc2] using hc)
      (by simpa only [hd0, hd1, hd2] using hd) hb
  · exact no_x_rectangle hSkew h2 hYZ (habi 0) ha
      (by simpa only [hd0, hd1, hd2] using hd)
      (by simpa only [hc0, hc1, hc2] using hc) hb
  · exact no_x_rectangle hSkew h2 hYZ (habi 0) ha
      (by simpa only [hc0, hc1, hc2] using hc)
      (by simpa only [hd0, hd1, hd2] using hd) hb
  · exact no_y_rectangle hSkew h3 hXZ (habi 1) ha
      (by simpa only [hd0, hd1, hd2] using hd)
      (by simpa only [hc0, hc1, hc2] using hc) hb
  · exact no_z_rectangle hSkew hXY (habi 2) ha
      (by simpa only [hd0, hd1, hd2] using hd)
      (by simpa only [hc0, hc1, hc2] using hc) hb
  · exact hbc (congrArg transversal (funext fun i => by fin_cases i <;> assumption)).symm

section Blocks

open Finset

variable [DecidableEq F]

abbrev Vertex (F : Type*) := (Fin 3 × F) ⊕ ((F × F) × Fin 2)

private def terminalEmbedding (F : Type*) : Fin 3 × F ↪ Vertex F :=
  ⟨Sum.inl, Sum.inl_injective⟩

private noncomputable def lifted (a : Fin 3 → F) : Finset (Vertex F) :=
  (transversal a).map (terminalEmbedding F)

omit [Field F] [DecidableEq F] in
@[simp] private theorem mem_lifted_terminal {a : Fin 3 → F} {i : Fin 3} {z : F} :
    Sum.inl (i, z) ∈ lifted a ↔ z = a i := by
  simp [lifted, terminalEmbedding]

omit [Field F] [DecidableEq F] in
@[simp] private theorem not_mem_lifted_private {a : Fin 3 → F} {v : (F × F) × Fin 2} :
    Sum.inr v ∉ lifted a := by
  simp [lifted, terminalEmbedding]

omit [Field F] [DecidableEq F] in
private theorem card_lifted (a : Fin 3 → F) : (lifted a).card = 3 := by
  rw [lifted, card_map, transversal, card_map, card_univ, Fintype.card_fin]

private def table (u : F × F) : Fin 3 → F := ![u.1, u.2, u.1 + u.2]

private noncomputable def block (u : F × F) : Finset (Vertex F) :=
  lifted (table u) ∪ {Sum.inr (u, 0), Sum.inr (u, 1)}

@[simp] private theorem mem_block_terminal {u : F × F} {i : Fin 3} {z : F} :
    Sum.inl (i, z) ∈ block u ↔ z = table u i := by
  simp [block]

@[simp] private theorem mem_block_private {u v : F × F} {j : Fin 2} :
    Sum.inr (v, j) ∈ block u ↔ v = u := by
  fin_cases j <;> simp [block]

private theorem card_block (u : F × F) : (block u).card = 5 := by
  unfold block
  rw [card_union_of_disjoint, card_lifted]
  · simp
  · simp [Finset.disjoint_right]

omit [DecidableEq F] in
private theorem table_two_coordinates {u v : F × F} {i j : Fin 3}
    (hij : i ≠ j) (hi : table u i = table v i) (hj : table u j = table v j) :
    u = v := by
  fin_cases i <;> fin_cases j <;> simp [table] at hi hj hij
  all_goals
    apply Prod.ext <;> first | assumption | linear_combination hi - hj | linear_combination hj - hi

private theorem block_intersection_unique {u v : F × F} (huv : u ≠ v) {r s : Vertex F}
    (hru : r ∈ block u) (hrv : r ∈ block v) (hsu : s ∈ block u) (hsv : s ∈ block v) :
    r = s := by
  rcases r with ⟨i, x⟩ | ⟨w, t⟩
  · rcases s with ⟨j, y⟩ | ⟨w, t⟩
    · have hxu := mem_block_terminal.mp hru
      have hxv := mem_block_terminal.mp hrv
      have hyu := mem_block_terminal.mp hsu
      have hyv := mem_block_terminal.mp hsv
      have hij : i = j := by
        by_contra hn
        exact huv (table_two_coordinates hn (hxu.symm.trans hxv) (hyu.symm.trans hyv))
      subst j
      exact congrArg Sum.inl (Prod.ext rfl (hxu.trans hyu.symm))
    · exact (huv ((mem_block_private.mp hsu).symm.trans (mem_block_private.mp hsv))).elim
  · exact (huv ((mem_block_private.mp hru).symm.trans (mem_block_private.mp hrv))).elim

private theorem no_disjoint_block_triples {u : F × F} {A B : Finset (Vertex F)}
    (hA : A ⊆ block u) (hB : B ⊆ block u) (hAc : A.card = 3) (hBc : B.card = 3)
    (hDisj : Disjoint A B) : False := by
  have hSize := card_le_card (Finset.union_subset hA hB)
  rw [card_union_of_disjoint hDisj, hAc, hBc, card_block] at hSize
  omega

/-- An edge is contained in one full block, or is an allowed transversal. -/
def constructionEdge (S : Set F) (E : Finset (Vertex F)) : Prop :=
  (∃ a : Fin 3 → F, E = lifted a ∧ baseEdge S (a 0) (a 1) (a 2)) ∨ ∃ u, E ⊆ block u

private theorem supported_by_private {S : Set F} {E : Finset (Vertex F)}
    (hE : constructionEdge S E) {u : F × F} {j : Fin 2}
    (hu : Sum.inr (u, j) ∈ E) : E ⊆ block u := by
  rcases hE with ⟨a, rfl, _⟩ | ⟨v, hv⟩
  · exact (not_mem_lifted_private hu).elim
  · obtain rfl := mem_block_private.mp (hv hu)
    exact hv

private theorem transversal_of_no_private {S : Set F} {E : Finset (Vertex F)}
    (hE : constructionEdge S E) (hCard : E.card = 3)
    (hNo : ∀ w : (F × F) × Fin 2, Sum.inr w ∉ E) :
    ∃ a : Fin 3 → F, E = lifted a ∧ baseEdge S (a 0) (a 1) (a 2) := by
  rcases hE with h | ⟨u, hSub⟩
  · exact h
  · have hIn : E ⊆ lifted (table u) := by
      intro v hv
      rcases v with ⟨i, w⟩ | w
      · exact mem_lifted_terminal.mpr (mem_block_terminal.mp (hSub hv))
      · exact (hNo w hv).elim
    refine ⟨table u, eq_of_subset_of_card_le hIn (by rw [card_lifted, hCard]), Or.inl ?_⟩
    simp [table]

private theorem impossible_block_split {S : Set F} {u : F × F} {A B C D : Finset (Vertex F)}
    (ha : A ⊆ block u) (hc : C ⊆ block u)
    (hb : constructionEdge S B) (hd : constructionEdge S D)
    (hAc : A.card = 3) (hBc : B.card = 3) (hCc : C.card = 3) (hDc : D.card = 3)
    (hab : Disjoint A B) (hcd : Disjoint C D) (heq : A ∪ B = C ∪ D) (hac : A ≠ C) : False := by
  have hAnot : ¬ A ⊆ C := fun h => hac (eq_of_subset_of_card_le h (by omega))
  obtain ⟨x, hx⟩ := sdiff_nonempty.mpr hAnot
  obtain ⟨hxA, hxC⟩ := mem_sdiff.mp hx
  have hxD : x ∈ D := by
    have h : x ∈ C ∪ D := heq ▸ mem_union_left B hxA
    exact (mem_union.mp h).resolve_left hxC
  by_cases hOther : ∃ w : (F × F) × Fin 2, Sum.inr w ∈ B ∨ Sum.inr w ∈ D
  · obtain ⟨⟨v, j⟩, hw⟩ := hOther
    have hv : v ≠ u := by
      intro he
      subst v
      rcases hw with hw | hw
      · exact no_disjoint_block_triples ha (supported_by_private hb hw) hAc hBc hab
      · exact no_disjoint_block_triples hc (supported_by_private hd hw) hCc hDc hcd
    have hwA : Sum.inr (v, j) ∉ A := fun h => hv (mem_block_private.mp (ha h))
    have hwC : Sum.inr (v, j) ∉ C := fun h => hv (mem_block_private.mp (hc h))
    have hwB : Sum.inr (v, j) ∈ B := hw.elim id fun h => by
      have hh : Sum.inr (v, j) ∈ A ∪ B := by rw [heq]; exact mem_union_right C h
      exact (mem_union.mp hh).resolve_left hwA
    have hwD : Sum.inr (v, j) ∈ D := hw.elim (fun h => by
      have hh : Sum.inr (v, j) ∈ C ∪ D := heq ▸ mem_union_right A h
      exact (mem_union.mp hh).resolve_left hwC) id
    have hCnot : ¬ C ⊆ A := fun h => hac (eq_of_subset_of_card_le h (by omega)).symm
    obtain ⟨y, hy⟩ := sdiff_nonempty.mpr hCnot
    obtain ⟨hyC, hyA⟩ := mem_sdiff.mp hy
    have hyB : y ∈ B := by
      have h : y ∈ A ∪ B := by rw [heq]; exact mem_union_left D hyC
      exact (mem_union.mp h).resolve_left hyA
    have hxy := block_intersection_unique hv.symm (ha hxA) (supported_by_private hd hwD hxD)
      (hc hyC) (supported_by_private hb hwB hyB)
    exact hyA (hxy ▸ hxA)
  · obtain ⟨b, rfl, -⟩ := transversal_of_no_private hb hBc (fun w h => hOther ⟨w, Or.inl h⟩)
    obtain ⟨d, rfl, -⟩ := transversal_of_no_private hd hDc (fun w h => hOther ⟨w, Or.inr h⟩)
    rcases x with ⟨i, z⟩ | w
    · let y : Vertex F := Sum.inl (i, b i)
      have hyB : y ∈ lifted b := by simp [y]
      have hNotEq : b i ≠ z := fun hh =>
        (disjoint_left.mp hab) (show y ∈ A by simpa [y, hh] using hxA) hyB
      have hyD : y ∉ lifted d := fun h =>
        hNotEq ((mem_lifted_terminal.mp h).trans (mem_lifted_terminal.mp hxD).symm)
      have h : y ∈ C ∪ lifted d := heq ▸ mem_union_right A hyB
      have hyC := (mem_union.mp h).resolve_right hyD
      exact hNotEq ((mem_block_terminal.mp (hc hyC)).trans (mem_block_terminal.mp (ha hxA)).symm)
    · exact not_mem_lifted_private hxD

/-- Inserting all triples of the five-vertex blocks preserves uniqueness
of disjoint unions for the allowed tripartite family. -/
theorem construction_no_repeated_union {S : Set F} (hSkew : ∀ z ∈ S, -z ∉ S)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) {A B C D : Finset (Vertex F)}
    (ha : constructionEdge S A) (hb : constructionEdge S B)
    (hc : constructionEdge S C) (hd : constructionEdge S D)
    (hAc : A.card = 3) (hBc : B.card = 3) (hCc : C.card = 3) (hDc : D.card = 3)
    (hab : Disjoint A B) (hcd : Disjoint C D) (heq : A ∪ B = C ∪ D)
    (hac : A ≠ C) (had : A ≠ D) (hbc : B ≠ C) (hbd : B ≠ D) : False := by
  by_cases hPri : ∃ w : (F × F) × Fin 2, Sum.inr w ∈ A ∪ B
  · obtain ⟨⟨u, j⟩, hu⟩ := hPri
    have hu' : Sum.inr (u, j) ∈ C ∪ D := heq ▸ hu
    rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hu' with hu' | hu'
    · exact impossible_block_split (supported_by_private ha hu) (supported_by_private hc hu') hb hd
        hAc hBc hCc hDc hab hcd heq hac
    · exact impossible_block_split (supported_by_private ha hu) (supported_by_private hd hu') hb hc
        hAc hBc hDc hCc hab hcd.symm (heq.trans (union_comm C D)) had
    · exact impossible_block_split (supported_by_private hb hu) (supported_by_private hc hu') ha hd
        hBc hAc hCc hDc hab.symm hcd ((union_comm B A).trans heq) hbc
    · exact impossible_block_split (supported_by_private hb hu) (supported_by_private hd hu') ha hc
        hBc hAc hDc hCc hab.symm hcd.symm ((union_comm B A).trans (heq.trans (union_comm C D))) hbd
  · have hPri' : ∀ w : (F × F) × Fin 2, Sum.inr w ∉ C ∪ D := fun w hw => hPri ⟨w, heq.symm ▸ hw⟩
    obtain ⟨a, rfl, ha'⟩ := transversal_of_no_private ha hAc (fun w h => hPri ⟨w, mem_union_left B h⟩)
    obtain ⟨b, rfl, hb'⟩ := transversal_of_no_private hb hBc (fun w h => hPri ⟨w, mem_union_right _ h⟩)
    obtain ⟨c, rfl, hc'⟩ := transversal_of_no_private hc hCc (fun w h => hPri' w (mem_union_left D h))
    obtain ⟨d, rfl, hd'⟩ := transversal_of_no_private hd hDc (fun w h => hPri' w (mem_union_right _ h))
    apply base_no_repeated_union hSkew h2 h3 ha' hb' hc' hd'
      ((disjoint_map (terminalEmbedding F)).mp hab) ((disjoint_map (terminalEmbedding F)).mp hcd)
    · apply map_injective (terminalEmbedding F)
      simpa only [map_union, lifted] using heq
    · exact fun h => hac (congrArg (Finset.map (terminalEmbedding F)) h)
    · exact fun h => hbc (congrArg (Finset.map (terminalEmbedding F)) h)

section Counting

variable [Fintype F]

private noncomputable def blockSubsets (k : ℕ) : Finset (Finset (Vertex F)) :=
  (univ : Finset (F × F)).biUnion fun u => (block u).powersetCard k

private theorem card_blockSubsets {k : ℕ} (hk : 2 ≤ k) :
    (blockSubsets (F := F) k).card = Fintype.card F ^ 2 * (5 : ℕ).choose k := by
  have hPairwise : ((univ : Finset (F × F)) : Set (F × F)).PairwiseDisjoint
      (fun u => (block u).powersetCard k) := by
    intro u _ v _ huv
    apply disjoint_left.mpr
    intro E hu hv
    obtain ⟨hU, hEc⟩ := mem_powersetCard.mp hu
    obtain ⟨hV, _⟩ := mem_powersetCard.mp hv
    have hSize : E.card ≤ 1 := card_le_one.mpr fun x hx y hy =>
      block_intersection_unique huv (hU hx) (hV hx) (hU hy) (hV hy)
    omega
  unfold blockSubsets
  rw [card_biUnion hPairwise]
  simp [card_powersetCard, card_block, Fintype.card_prod, pow_two]

def changed (u : F × F) : Fin 3 → F := ![u.1, u.2, 2 * u.1 + 3 * u.2]

def shiftedInput (q : F × F) : F × F := (q.1 - 2 * q.2, q.2)

omit [DecidableEq F] [Fintype F] in
theorem injective_shifted_input : Function.Injective (shiftedInput (F := F)) := by
  rintro ⟨d, y⟩ ⟨d', y'⟩ h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  change y = y' at h₂
  subst y'
  change d - 2 * y = d' - 2 * y at h₁
  exact Prod.ext (sub_left_inj.mp h₁) rfl

omit [DecidableEq F] [Fintype F] in
private theorem injective_changed : Function.Injective (fun u : F × F => lifted (changed u)) := by
  intro u v h
  change lifted (changed u) = lifted (changed v) at h
  have h₀ : Sum.inl (0, u.1) ∈ lifted (changed u) := by simp [changed]
  have h₁ : Sum.inl (1, u.2) ∈ lifted (changed u) := by simp [changed]
  rw [h] at h₀ h₁
  apply Prod.ext
  · simpa [changed] using mem_lifted_terminal.mp h₀
  · simpa [changed] using mem_lifted_terminal.mp h₁

private noncomputable def addedTriples (S : Finset F) : Finset (Finset (Vertex F)) :=
  (S ×ˢ (univ : Finset F)).image fun q => lifted (changed (shiftedInput q))

private theorem card_addedTriples (S : Finset F) :
    (addedTriples S).card = S.card * Fintype.card F := by
  have hi : Function.Injective (fun q : F × F => lifted (changed (shiftedInput q))) :=
    injective_changed.comp injective_shifted_input
  unfold addedTriples
  rw [card_image_of_injective _ hi, card_product, card_univ]

omit [DecidableEq F] [Fintype F] in
private theorem added_baseEdge {S : Finset F} {q : F × F} (hq : q.1 ∈ S) :
    baseEdge (S : Set F) (changed (shiftedInput q) 0) (changed (shiftedInput q) 1)
      (changed (shiftedInput q) 2) := by
  right
  change 2 * (q.1 - 2 * q.2) + 3 * q.2 = 2 * (q.1 - 2 * q.2) + 3 * q.2 ∧
    2 * (q.1 - 2 * q.2) + 3 * q.2 - (q.1 - 2 * q.2) - q.2 ∈ (S : Set F)
  refine ⟨rfl, ?_⟩
  have hEq : 2 * (q.1 - 2 * q.2) + 3 * q.2 - (q.1 - 2 * q.2) - q.2 = q.1 := by ring
  rwa [hEq]

private theorem disjoint_added_block {S : Finset F} (hZero : (0 : F) ∉ S) :
    Disjoint (blockSubsets (F := F) 3) (addedTriples S) := by
  apply disjoint_left.mpr
  intro E hBlock hAdd
  obtain ⟨u, -, hE⟩ := mem_biUnion.mp hBlock
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hAdd
  have hSub := (mem_powersetCard.mp hE).1
  let v := shiftedInput q
  have h₀ : v.1 = u.1 := by
    have h := mem_block_terminal.mp (hSub (show Sum.inl (0, v.1) ∈ lifted (changed v) by simp [changed]))
    simpa [table] using h
  have h₁ : v.2 = u.2 := by
    have h := mem_block_terminal.mp (hSub (show Sum.inl (1, v.2) ∈ lifted (changed v) by simp [changed]))
    simpa [table] using h
  have h₂ : 2 * v.1 + 3 * v.2 = u.1 + u.2 := by
    have h := mem_block_terminal.mp
      (hSub (show Sum.inl (2, 2 * v.1 + 3 * v.2) ∈ lifted (changed v) by simp [changed]))
    simpa [table] using h
  have hV : v.1 + 2 * v.2 = 0 := by linear_combination h₂ - h₀ - h₁
  have hq0 : q.1 = 0 := by dsimp [v, shiftedInput] at hV; linear_combination hV
  exact hZero (hq0 ▸ (mem_product.mp hq).1)

/-- All triples in each block, together with the selected alternate transversals. -/
noncomputable def family (S : Finset F) : Finset (Finset (Vertex F)) :=
  blockSubsets 3 ∪ addedTriples S

theorem family_card {S : Finset F} (hZero : (0 : F) ∉ S) :
    (family S).card = 10 * Fintype.card F ^ 2 + S.card * Fintype.card F := by
  rw [family, card_union_of_disjoint (disjoint_added_block hZero), card_blockSubsets (by decide),
    card_addedTriples]
  rw [show (5 : ℕ).choose 3 = 10 by decide, Nat.mul_comm (Fintype.card F ^ 2) 10]

private theorem family_edge {S : Finset F} {e : Finset (Vertex F)} (he : e ∈ family S) :
    constructionEdge (S : Set F) e ∧ e.card = 3 := by
  rcases mem_union.mp he with he | he
  · obtain ⟨u, -, hE⟩ := mem_biUnion.mp he
    obtain ⟨hSub, hEc⟩ := mem_powersetCard.mp hE
    exact ⟨Or.inr ⟨u, hSub⟩, hEc⟩
  · obtain ⟨q, hq, rfl⟩ := mem_image.mp he
    exact ⟨Or.inl ⟨changed (shiftedInput q), rfl, added_baseEdge (mem_product.mp hq).1⟩, card_lifted _⟩

theorem family_uniform (S : Finset F) : ∀ e ∈ family S, e.card = 3 :=
  fun _ he => (family_edge he).2

theorem family_no_repeat (S : Finset F) (hS : ∀ z ∈ S, -z ∉ S)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    ¬ (family S).HasRepeatedDisjointUnion := by
  rintro ⟨A, hA, B, hB, C, hC, D, hD, hAB, hCD, hUnion, -, -, hac, had, hbc, hbd⟩
  obtain ⟨hAe, hAc⟩ := family_edge hA
  obtain ⟨hBe, hBc⟩ := family_edge hB
  obtain ⟨hCe, hCc⟩ := family_edge hC
  obtain ⟨hDe, hDc⟩ := family_edge hD
  exact construction_no_repeated_union hS h2 h3 hAe hBe hCe hDe hAc hBc hCc hDc hAB hCD hUnion
    hac had hbc hbd

omit [DecidableEq F] [Fintype F] in
private theorem table_covers_two {i j : Fin 3} (hij : i ≠ j) (x y : F) :
    ∃ u : F × F, table u i = x ∧ table u j = y := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact ⟨(x, y), rfl, rfl⟩
  · exact ⟨(x, y - x), rfl, by change x + (y - x) = y; ring⟩
  · exact ⟨(y, x), rfl, rfl⟩
  · exact (hij rfl).elim
  · exact ⟨(y - x, x), rfl, by change y - x + x = y; ring⟩
  · exact ⟨(y, x - y), by change y + (x - y) = x; ring, rfl⟩
  · exact ⟨(x - y, y), by change x - y + y = x; ring, rfl⟩
  · exact (hij rfl).elim

omit [Fintype F] in
private theorem terminal_pair_in_block {a : Fin 3 → F} {P : Finset (Vertex F)}
    (hp : P ⊆ lifted a) (hpc : P.card = 2) : ∃ u : F × F, P ⊆ block u := by
  obtain ⟨v, w, hvw, rfl⟩ := card_eq_two.mp hpc
  have hv := hp (mem_insert_self _ _)
  have hw := hp (mem_insert_of_mem (mem_singleton_self _))
  rcases v with ⟨i, x⟩ | v
  · rcases w with ⟨j, y⟩ | w
    · have hix := mem_lifted_terminal.mp hv
      have hjy := mem_lifted_terminal.mp hw
      have hij : i ≠ j := by
        intro he
        subst j
        exact hvw (congrArg Sum.inl (Prod.ext rfl (hix.trans hjy.symm)))
      obtain ⟨u, hu, hu'⟩ := table_covers_two hij x y
      refine ⟨u, fun z hz => ?_⟩
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_block_terminal.mpr hu.symm
      · obtain rfl := mem_singleton.mp hz
        exact mem_block_terminal.mpr hu'.symm
    · exact (not_mem_lifted_private hw).elim
  · exact (not_mem_lifted_private hv).elim

/-- The two-element subsets covered by at least one edge. -/
def pairShadow {U : Type*} [DecidableEq U] (H : Finset (Finset U)) : Finset (Finset U) :=
  H.biUnion fun e => e.powersetCard 2

omit [Field F] [Fintype F] [DecidableEq F] in
theorem pairShadow_eq_filter {U : Type*} [Fintype U] [DecidableEq U] (H : Finset (Finset U)) :
    pairShadow H = (by classical exact (univ.powersetCard 2).filter (fun P => ∃ e ∈ H, P ⊆ e)) := by
  classical
  ext P
  constructor
  · intro h
    obtain ⟨e, he, hp⟩ := mem_biUnion.mp h
    obtain ⟨hSub, hCard⟩ := mem_powersetCard.mp hp
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hCard⟩, e, he, hSub⟩
  · intro h
    obtain ⟨hp, e, he, hSub⟩ := mem_filter.mp h
    exact mem_biUnion.mpr ⟨e, he, mem_powersetCard.mpr ⟨hSub, (mem_powersetCard.mp hp).2⟩⟩

private theorem shadow_eq_blockSubsets (S : Finset F) :
    pairShadow (family S) = blockSubsets 2 := by
  ext P
  constructor
  · intro h
    obtain ⟨e, he, hpE⟩ := mem_biUnion.mp h
    obtain ⟨hp, hpc⟩ := mem_powersetCard.mp hpE
    have hBlock : ∃ u : F × F, P ⊆ block u := by
      rcases (family_edge he).1 with ⟨a, rfl, -⟩ | ⟨u, hu⟩
      · exact terminal_pair_in_block hp hpc
      · exact ⟨u, hp.trans hu⟩
    obtain ⟨u, hu⟩ := hBlock
    exact mem_biUnion.mpr ⟨u, mem_univ _, mem_powersetCard.mpr ⟨hu, hpc⟩⟩
  · intro h
    obtain ⟨u, -, hu⟩ := mem_biUnion.mp h
    obtain ⟨hp, hpc⟩ := mem_powersetCard.mp hu
    have hlt : P.card < (block u).card := by rw [hpc, card_block]; decide
    obtain ⟨v, hv⟩ := sdiff_nonempty_of_card_lt_card hlt
    obtain ⟨hvU, hvP⟩ := mem_sdiff.mp hv
    have hE : insert v P ∈ family S := by
      apply mem_union_left _
      refine mem_biUnion.mpr ⟨u, mem_univ _, mem_powersetCard.mpr ⟨?_, ?_⟩⟩
      · exact insert_subset hvU hp
      · rw [card_insert_of_notMem hvP, hpc]
    exact mem_biUnion.mpr ⟨insert v P, hE, mem_powersetCard.mpr ⟨subset_insert _ _, hpc⟩⟩

theorem family_shadow_card (S : Finset F) :
    (pairShadow (family S)).card = 10 * Fintype.card F ^ 2 := by
  rw [shadow_eq_blockSubsets, card_blockSubsets (by decide)]
  rw [show (5 : ℕ).choose 2 = 10 by decide, Nat.mul_comm (Fintype.card F ^ 2) 10]

omit [Field F] [DecidableEq F] in
theorem vertex_card : Fintype.card (Vertex F) = 2 * Fintype.card F ^ 2 + 3 * Fintype.card F := by
  simp only [Vertex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

end Counting

end Blocks

section PrimeFields

open Finset

def half (p : ℕ) : Finset (ZMod p) :=
  (Icc 1 ((p - 1) / 2)).image fun d : ℕ => (d : ZMod p)

theorem half_skew (p : ℕ) : ∀ z ∈ half p, -z ∉ half p := by
  intro z hz hNeg
  obtain ⟨a, ha, hA⟩ := mem_image.mp hz
  obtain ⟨b, hb, hB⟩ := mem_image.mp hNeg
  have ha' := mem_Icc.mp ha
  have hb' := mem_Icc.mp hb
  have plusZero : ((a + b : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_add, hA, hB, add_neg_cancel]
  have hd := (ZMod.natCast_eq_zero_iff (a+b) p).mp plusZero
  have hlt : a + b < p := by omega
  exact hlt.not_ge (Nat.le_of_dvd (by omega) hd)

theorem half_card {p : ℕ} (hp : 5 ≤ p) : (half p).card = (p - 1) / 2 := by
  unfold half
  rw [card_image_of_injOn, Nat.card_Icc]
  · omega
  · intro a ha b hb hab
    have haLt : a < p := by have := (mem_Icc.mp ha).2; omega
    have hbLt : b < p := by have := (mem_Icc.mp hb).2; omega
    have h := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt haLt, ZMod.val_natCast_of_lt hbLt] at h

/-- For each prime p≥5, this family has 2p²+3p vertices, no repeated
disjoint unions, and p(p-1)/2 more edges than shadow pairs. The ratio
of this excess to the number of vertices tends to 1/4. -/
theorem prime_field_shadow_gap (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ H : Finset (Finset (Vertex (ZMod p))),
      (∀ e ∈ H, e.card = 3) ∧ ¬ H.HasRepeatedDisjointUnion ∧
      Fintype.card (Vertex (ZMod p)) = 2 * p ^ 2 + 3 * p ∧
      H.card = 10 * p ^ 2 + ((p - 1) / 2) * p ∧ (pairShadow H).card = 10 * p ^ 2 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 3 p).mp h
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  have h0 : (0 : ZMod p) ∉ half p := fun hz => half_skew p 0 hz (by simpa using hz)
  refine ⟨family (half p), family_uniform _, family_no_repeat _ (half_skew p) h2 h3, ?_, ?_, ?_⟩
  · rw [vertex_card, ZMod.card]
  · rw [family_card h0, ZMod.card, half_card hp]
  · rw [family_shadow_card, ZMod.card]

end PrimeFields

#print axioms no_z_rectangle
#print axioms no_x_rectangle
#print axioms no_y_rectangle
#print axioms base_no_repeated_union
#print axioms construction_no_repeated_union
#print axioms family_card
#print axioms family_no_repeat
#print axioms family_shadow_card
#print axioms pairShadow_eq_filter
#print axioms prime_field_shadow_gap

end Erdos643ShadowGap
