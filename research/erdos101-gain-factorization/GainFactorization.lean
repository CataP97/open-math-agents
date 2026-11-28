import Mathlib

namespace Erdos101LiftPotentials

variable {X Y Z V : Type*} [AddCommGroup V] [Module ℝ V]

def lift (h : ℝˣ) (p : V) : ℝ × V := ((h : ℝ), (h : ℝ) • p)

/-- Two systems of factored edge weights on disjoint roles can always be
assembled into a single homogeneous lift. A common scaling keeps the
first-role weights nonzero. -/
theorem assemble [Finite X]
    (T : Set (X × Y × Z)) (px : X → V) (py : Y → V) (pz : Z → V)
    (ratio : X × Y × Z → ℝ) (a c : X → ℝˣ) (b : Y → ℝˣ) (d : Z → ℝˣ)
    (hline : ∀ e ∈ T, pz e.2.2 = (1 - ratio e) • px e.1 + ratio e • py e.2.1)
    (hxy : ∀ e ∈ T, (b e.2.1 : ℝ) * ratio e = (a e.1 : ℝ) * (1 - ratio e))
    (hxz : ∀ e ∈ T, (d e.2.2 : ℝ) = (c e.1 : ℝ) * (1 - ratio e)) :
    ∃ (hx : X → ℝˣ) (hy : Y → ℝˣ) (hz : Z → ℝˣ) (s : X → ℝˣ),
      (∀ x, s x ≠ 1) ∧ ∀ e ∈ T,
        lift (hz e.2.2) (pz e.2.2) =
          (1 - (s e.1 : ℝ)) • lift (hx e.1) (px e.1) +
            (s e.1 : ℝ) • lift (hy e.2.1) (py e.2.1) := by
  classical
  let := Fintype.ofFinite X
  let bad := insert (0 : ℝ) (Finset.univ.image fun x : X => (c x : ℝ) / (a x : ℝ))
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset bad
  have hk0 : k ≠ 0 := fun h => hk (h ▸ Finset.mem_insert_self _ _)
  have hu (x : X) : (c x : ℝ) - k * (a x : ℝ) ≠ 0 := by
    intro h
    have hquot : k = (c x : ℝ) / (a x : ℝ) :=
      (eq_div_iff (a x).ne_zero).2 (sub_eq_zero.mp h).symm
    exact hk (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hquot.symm⟩))
  let hx (x : X) := (Units.mk0 ((c x : ℝ) - k * (a x : ℝ)) (hu x))⁻¹
  let hy (y : Y) := (Units.mk0 k hk0 * b y)⁻¹
  let hz (z : Z) := (d z)⁻¹
  let s (x : X) := Units.mk0 k hk0 * a x / c x
  refine ⟨hx, hy, hz, s, ?_, ?_⟩
  · intro x h
    have hv := congrArg (fun u : ℝˣ => (u : ℝ)) h
    simp only [s, Units.val_div_eq_div_val, Units.val_mul, Units.val_mk0, Units.val_one] at hv
    have hm := (div_eq_iff (c x).ne_zero).mp hv
    exact hu x (sub_eq_zero.mpr (by simpa using hm.symm))
  · rintro ⟨x, y, z⟩ he
    let t := ratio (x, y, z)
    have hac : (d z : ℝ) = (c x : ℝ) * (1 - t) := hxz _ he
    have hab : (b y : ℝ) * t = (a x : ℝ) * (1 - t) := hxy _ he
    have hnt : 1 - t ≠ 0 := fun h => (d z).ne_zero (by rw [hac, h, mul_zero])
    have hA : (1 - (s x : ℝ)) * (hx x : ℝ) = (hz z : ℝ) * (1 - t) := by
      simp only [s, hx, hz, Units.val_div_eq_div_val, Units.val_inv_eq_inv_val,
        Units.val_mul, Units.val_mk0]
      rw [hac]
      field_simp [hu x, (c x).ne_zero, hnt]
    have hB : (s x : ℝ) * (hy y : ℝ) = (hz z : ℝ) * t := by
      simp only [s, hy, hz, Units.val_div_eq_div_val, Units.val_inv_eq_inv_val,
        Units.val_mul, Units.val_mk0]
      rw [hac]
      field_simp [hk0, (b y).ne_zero, (c x).ne_zero, hnt]
      linear_combination -hab
    refine Prod.ext ?_ ?_
    · change (hz z : ℝ) = (1 - (s x : ℝ)) * (hx x : ℝ) + (s x : ℝ) * (hy y : ℝ)
      rw [hA, hB]
      ring
    · change (hz z : ℝ) • pz z =
        (1 - (s x : ℝ)) • ((hx x : ℝ) • px x) + (s x : ℝ) • ((hy y : ℝ) • py y)
      have hg : pz z = (1 - t) • px x + t • py y := hline _ he
      simp only [hg, smul_add, smul_smul, hA, hB]

private theorem equal_coefficients {x y : V} (hxy : x ≠ y) {a b d t : ℝ}
    (hscalar : d = a + b)
    (hvector : d • ((1 - t) • x + t • y) = a • x + b • y) :
    a = d * (1 - t) ∧ b = d * t := by
  have hdiff : (b - d * t) • (y - x) = 0 := by
    calc
      _ = (a • x + b • y) - d • ((1 - t) • x + t • y) := by
        have ha : a = d * (1 - t) - (b - d * t) := by linarith
        rw [ha]
        module
      _ = 0 := sub_eq_zero.mpr hvector.symm
  obtain hb | hyx := smul_eq_zero.mp hdiff
  · constructor <;> linarith
  · exact (hxy (sub_eq_zero.mp hyx).symm).elim

/-- A lift on a family with distinct first and second points produces the two
factorizations. Each uses only the ratio of the original affine triple. -/
theorem factor_of_lift
    (T : Set (X × Y × Z)) (px : X → V) (py : Y → V) (pz : Z → V)
    (ratio : X × Y × Z → ℝ)
    (hdistinct : ∀ e ∈ T, px e.1 ≠ py e.2.1)
    (hline : ∀ e ∈ T, pz e.2.2 = (1 - ratio e) • px e.1 + ratio e • py e.2.1)
    (hx : X → ℝˣ) (hy : Y → ℝˣ) (hz : Z → ℝˣ) (s : X → ℝˣ) (hs : ∀ x, s x ≠ 1)
    (h : ∀ e ∈ T, lift (hz e.2.2) (pz e.2.2) =
        (1 - (s e.1 : ℝ)) • lift (hx e.1) (px e.1) +
          (s e.1 : ℝ) • lift (hy e.2.1) (py e.2.1)) :
    ∃ (a c : X → ℝˣ) (b : Y → ℝˣ) (d : Z → ℝˣ),
      (∀ e ∈ T, (b e.2.1 : ℝ) * ratio e = (a e.1 : ℝ) * (1 - ratio e)) ∧
      (∀ e ∈ T, (d e.2.2 : ℝ) = (c e.1 : ℝ) * (1 - ratio e)) := by
  have hs0 (x : X) : 1 - (s x : ℝ) ≠ 0 := by
    intro hz
    apply hs x
    exact Units.ext (sub_eq_zero.mp hz).symm
  let weight (x : X) := Units.mk0 (1 - (s x : ℝ)) (hs0 x) * hx x
  let a (x : X) := s x / weight x
  let c (x : X) := (weight x)⁻¹
  have hcoef (e : X × Y × Z) (he : e ∈ T) :
      (1 - (s e.1 : ℝ)) * (hx e.1 : ℝ) = (hz e.2.2 : ℝ) * (1 - ratio e) ∧
      (s e.1 : ℝ) * (hy e.2.1 : ℝ) = (hz e.2.2 : ℝ) * ratio e := by
    have hscalar := congrArg Prod.fst (h e he)
    have hvector := congrArg Prod.snd (h e he)
    change (hz e.2.2 : ℝ) =
      (1 - (s e.1 : ℝ)) * (hx e.1 : ℝ) + (s e.1 : ℝ) * (hy e.2.1 : ℝ) at hscalar
    change (hz e.2.2 : ℝ) • pz e.2.2 =
      (1 - (s e.1 : ℝ)) • ((hx e.1 : ℝ) • px e.1) +
        (s e.1 : ℝ) • ((hy e.2.1 : ℝ) • py e.2.1) at hvector
    rw [hline e he, smul_smul, smul_smul] at hvector
    exact equal_coefficients (hdistinct e he) hscalar hvector
  refine ⟨a, c, fun y => (hy y)⁻¹, fun z => (hz z)⁻¹, ?_, ?_⟩
  · intro e he
    obtain ⟨ha, hb⟩ := hcoef e he
    simp only [a, weight, Units.val_div_eq_div_val, Units.val_mul, Units.val_mk0,
      Units.val_inv_eq_inv_val]
    rw [ha]
    have hnt : 1 - ratio e ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at ha
      exact (mul_ne_zero (hs0 e.1) (hx e.1).ne_zero) ha
    field_simp [(hy e.2.1).ne_zero, (hz e.2.2).ne_zero, hnt]
    linear_combination -hb
  · intro e he
    have ha := (hcoef e he).1
    simp only [c, weight, Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val]
    rw [ha]
    have hnt : 1 - ratio e ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at ha
      exact (mul_ne_zero (hs0 e.1) (hx e.1).ne_zero) ha
    field_simp [(hz e.2.2).ne_zero, hnt]

#print axioms assemble
#print axioms factor_of_lift


/-- A family of ordered triples with distinct entries has a subfamily of
at least one twenty-seventh the size with disjoint coordinate roles. -/
theorem exists_separated_roles {P : Type*} [Finite P]
    (T : Finset (P × P × P)) (hdistinct : ∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2) :
    ∃ color : P → Fin 3,
      T.card ≤ 27 * (T.filter (fun e => color e.1 = 0 ∧ color e.2.1 = 1 ∧ color e.2.2 = 2)).card := by
  classical
  let := Fintype.ofFinite P
  let colorings : Finset (P → Fin 3) := Finset.univ
  let good (c : P → Fin 3) (e : P × P × P) := c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2
  let valid := (colorings ×ˢ T).filter (fun a => good a.1 a.2)
  let assign (c : P → Fin 3) (e : P × P × P) :=
    Function.update (Function.update (Function.update c e.1 0) e.2.1 1) e.2.2 2
  let encode (a : (P → Fin 3) × (P × P × P)) :=
    ((assign a.1 a.2, a.2), (a.1 a.2.1, a.1 a.2.2.1, a.1 a.2.2.2))
  let metadata : Finset (Fin 3 × Fin 3 × Fin 3) := Finset.univ
  have hmaps : Set.MapsTo encode (colorings ×ˢ T : Finset _) (valid ×ˢ metadata : Finset _) := by
    rintro ⟨c, e⟩ ha
    have he := (Finset.mem_product.mp ha).2
    obtain ⟨hxy, hxz, hyz⟩ := hdistinct e he
    have hg : good (assign c e) e := by
      simp [good, assign, hxy, hxz, hyz]
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, he⟩, hg⟩, Finset.mem_univ _⟩
  have hinj : Set.InjOn encode (colorings ×ˢ T : Finset _) := by
    rintro ⟨c, e⟩ _ ⟨d, f⟩ _ h
    have hef : e = f := congrArg (fun a => a.1.2) h
    subst f
    have ha : assign c e = assign d e := congrArg (fun a => a.1.1) h
    have hx : c e.1 = d e.1 := congrArg (fun a => a.2.1) h
    have hy : c e.2.1 = d e.2.1 := congrArg (fun a => a.2.2.1) h
    have hz : c e.2.2 = d e.2.2 := congrArg (fun a => a.2.2.2) h
    refine Prod.ext (funext fun p => ?_) rfl
    by_cases hpx : p = e.1
    · simpa [hpx] using hx
    by_cases hpy : p = e.2.1
    · simpa [hpy] using hy
    by_cases hpz : p = e.2.2
    · simpa [hpz] using hz
    simpa [assign, hpx, hpy, hpz] using congrFun ha p
  have hinjection := Finset.card_le_card_of_injOn encode hmaps hinj
  have hm : metadata.card = 27 := by simp [metadata, Fintype.card_prod]
  rw [Finset.card_product, Finset.card_product, hm] at hinjection
  have hc : colorings.Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨c, -, hmax⟩ := colorings.exists_max_image (fun c => (T.filter (good c)).card) hc
  have hvalid : valid.card ≤ colorings.card * (T.filter (good c)).card := by
    calc
      valid.card = ∑ a ∈ colorings ×ˢ T, if good a.1 a.2 then 1 else 0 :=
        (Finset.sum_boole (R := ℕ) (fun a => good a.1 a.2) (colorings ×ˢ T)).symm
      _ = ∑ c' ∈ colorings, (T.filter (good c')).card := by
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro c' _
        exact Finset.sum_boole (R := ℕ) (good c') T
      _ ≤ ∑ _ ∈ colorings, (T.filter (good c)).card := Finset.sum_le_sum hmax
      _ = _ := by simp
  refine ⟨c, ?_⟩
  have hmul : colorings.card * T.card ≤ colorings.card * (27 * (T.filter (good c)).card) := by
    calc
      _ ≤ valid.card * 27 := hinjection
      _ ≤ (colorings.card * (T.filter (good c)).card) * 27 := Nat.mul_le_mul_right 27 hvalid
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Finset.card_pos.mpr hc)

#print axioms exists_separated_roles


theorem rectangle_identity {X Y : Type*} (a : X → ℝˣ) (b : Y → ℝˣ)
    (ratio : X → Y → ℝ) (hnz : ∀ x y, ratio x y ≠ 0)
    (h : ∀ x y, (b y : ℝ) * ratio x y = (a x : ℝ) * (1 - ratio x y))
    (x₀ x₁ : X) (y₀ y₁ : Y) :
    ((1 - ratio x₀ y₀) / ratio x₀ y₀) * ((1 - ratio x₁ y₁) / ratio x₁ y₁) =
      ((1 - ratio x₀ y₁) / ratio x₀ y₁) * ((1 - ratio x₁ y₀) / ratio x₁ y₀) := by
  let gain (x : X) (y : Y) := (1 - ratio x y) / ratio x y
  have hgain (x : X) (y : Y) : (a x : ℝ) * gain x y = (b y : ℝ) := by
    dsimp [gain]
    rw [← mul_div_assoc, div_eq_iff (hnz x y)]
    exact (h x y).symm
  change gain x₀ y₀ * gain x₁ y₁ = gain x₀ y₁ * gain x₁ y₀
  apply mul_left_cancel₀ (mul_ne_zero (a x₀).ne_zero (a x₁).ne_zero)
  calc
    _ = ((a x₀ : ℝ) * gain x₀ y₀) * ((a x₁ : ℝ) * gain x₁ y₁) := by ring
    _ = (b y₀ : ℝ) * (b y₁ : ℝ) := by rw [hgain, hgain]
    _ = ((a x₀ : ℝ) * gain x₀ y₁) * ((a x₁ : ℝ) * gain x₁ y₀) := by
      rw [hgain, hgain, mul_comm]
    _ = _ := by ring

noncomputable def exampleRatio (x y : Fin 2) : ℝ :=
  if x = 1 ∧ y = 1 then 1 / 3 else 1 / 2

/-- An obstruction on four selected triples, regardless of the scales allowed
at their third points. -/
theorem example_cannot_factor (a b : Fin 2 → ℝˣ) :
    ¬ ∀ x y, (b y : ℝ) * exampleRatio x y = (a x : ℝ) * (1 - exampleRatio x y) := by
  intro h
  have hnz (x y : Fin 2) : exampleRatio x y ≠ 0 := by
    unfold exampleRatio
    split <;> norm_num
  have hrect := rectangle_identity a b exampleRatio hnz h 0 1 0 1
  norm_num [exampleRatio] at hrect

/-- The rectangle ratios can be realized as affine divisions in the plane, but
there is no homogeneous lift for the four specified ordered triples. -/
theorem example_no_lift :
    let px : Fin 2 → ℝ × ℝ := fun i => (0, 3 * (i.val : ℝ))
    let py : Fin 2 → ℝ × ℝ := fun j => (4, 4 * (j.val : ℝ))
    let pz : Fin 2 × Fin 2 → ℝ × ℝ := fun z =>
      (1 - exampleRatio z.1 z.2) • px z.1 + exampleRatio z.1 z.2 • py z.2
    ¬ ∃ (hx hy : Fin 2 → ℝˣ) (hz : Fin 2 × Fin 2 → ℝˣ) (s : Fin 2 → ℝˣ),
      (∀ x, s x ≠ 1) ∧ ∀ i j,
        lift (hz (i, j)) (pz (i, j)) =
          (1 - (s i : ℝ)) • lift (hx i) (px i) + (s i : ℝ) • lift (hy j) (py j) := by
  intro px py pz
  rintro ⟨hx, hy, hz, s, hs, hlift⟩
  let T : Set (Fin 2 × Fin 2 × (Fin 2 × Fin 2)) := {e | e.2.2 = (e.1, e.2.1)}
  let ratio (e : Fin 2 × Fin 2 × (Fin 2 × Fin 2)) : ℝ := exampleRatio e.1 e.2.1
  have hdistinct : ∀ e ∈ T, px e.1 ≠ py e.2.1 := by
    intro e _ he
    have h := congrArg Prod.fst he
    norm_num [px, py] at h
  have hline : ∀ e ∈ T, pz e.2.2 = (1 - ratio e) • px e.1 + ratio e • py e.2.1 := by
    rintro ⟨i, j, z⟩ he
    have he' : z = (i, j) := he
    subst z
    rfl
  obtain ⟨a, c, b, d, hxy, hxz⟩ := factor_of_lift T px py pz ratio hdistinct hline hx hy hz s hs (by
    rintro ⟨i, j, z⟩ he
    have he' : z = (i, j) := he
    subst z
    exact hlift i j)
  exact example_cannot_factor a b (fun i j => hxy (i, j, (i, j)) rfl)

#print axioms example_no_lift
#print axioms rectangle_identity
#print axioms example_cannot_factor

end Erdos101LiftPotentials
