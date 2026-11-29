import Mathlib

/-! Balanced rectangles correspond to identical intersections on the row line. -/

namespace Erdos101ProjectiveRectangles

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def projectiveLine (u v : V) : Submodule ℝ V :=
  Submodule.span ℝ ({u,v} : Set V)

theorem line_scaled (u v : V) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    projectiveLine (a • u) (b • v) = projectiveLine u v := by
  apply le_antisymm
  · intro z hz
    obtain ⟨r,s,hr⟩ := Submodule.mem_span_pair.mp hz
    exact Submodule.mem_span_pair.mpr ⟨r*a,s*b,by simpa only [mul_smul] using hr⟩
  · intro z hz
    obtain ⟨r,s,hr⟩ := Submodule.mem_span_pair.mp hz
    have hA : a⁻¹ • (a • u) = u := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
    have hB : b⁻¹ • (b • v) = v := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
    refine Submodule.mem_span_pair.mpr ⟨r*a⁻¹,s*b⁻¹,?_⟩
    rw [mul_smul, mul_smul, hA, hB, hr]

theorem row_line_intersection {x y t : V} (hout : t ∉ projectiveLine x y) (a b : ℝ) :
    projectiveLine x y ⊓ projectiveLine (t-a•x) (t-b•y) =
      Submodule.span ℝ ({b•y-a•x} : Set V) := by
  let L := projectiveLine x y
  let M := projectiveLine (t-a•x) (t-b•y)
  have hx : x∈L := Submodule.mem_span_pair.mpr ⟨1,0,by simp⟩
  have hy : y∈L := Submodule.mem_span_pair.mpr ⟨0,1,by simp⟩
  apply le_antisymm
  · intro z hz
    obtain ⟨r,s,hr⟩ := Submodule.mem_span_pair.mp (show z∈M from hz.2)
    have hzL : z∈L := hz.1
    have hsum : (r+s)•t∈L := by
      have hh := L.add_mem (L.add_mem hzL (L.smul_mem (r*a) hx)) (L.smul_mem (s*b) hy)
      have he : z+(r*a)•x+(s*b)•y=(r+s)•t := by rw [← hr]; module
      exact he ▸ hh
    have hrs : r+s=0 := by
      by_contra hn
      apply hout
      simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using L.smul_mem (r+s)⁻¹ hsum
    have hs : s= -r := by linarith
    refine Submodule.mem_span_singleton.mpr ⟨r,?_⟩
    rw [← hr, hs]
    module
  · apply Submodule.span_le.mpr
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    rw [hz]
    refine ⟨L.sub_mem (L.smul_mem b hy) (L.smul_mem a hx),?_⟩
    have hu : t-a•x ∈ M := Submodule.mem_span_pair.mpr ⟨1,0,by simp⟩
    have hv : t-b•y ∈ M := Submodule.mem_span_pair.mpr ⟨0,1,by simp⟩
    have he : (t-a•x)-(t-b•y)=b•y-a•x := by module
    exact he ▸ M.sub_mem hu hv

private theorem span_direction_le {x y : V} {a b c d : ℝ} (hc : c ≠ 0) (h : a*d=c*b) :
    Submodule.span ℝ ({b•y-a•x} : Set V) ≤ Submodule.span ℝ ({d•y-c•x} : Set V) := by
  apply Submodule.span_le.mpr
  intro z hz
  rw [Set.mem_singleton_iff] at hz
  rw [hz]
  refine Submodule.mem_span_singleton.mpr ⟨a/c,?_⟩
  have hcc : (a/c)*c=a := div_mul_cancel₀ _ hc
  have hdd : (a/c)*d=b := by
    calc
      _ = (a*d)/c := by ring
      _ = (c*b)/c := by rw [h]
      _ = _ := by field_simp
  rw [smul_sub, smul_smul, smul_smul, hcc, hdd]

theorem row_direction_eq_iff {x y : V}
    (hrow : ∀ s t : ℝ, s•x+t•y=0 → s=0 ∧ t=0)
    {a b c d : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
    Submodule.span ℝ ({b•y-a•x} : Set V) =
      Submodule.span ℝ ({d•y-c•x} : Set V) ↔ a*d=c*b := by
  constructor
  · intro he
    have hm : b•y-a•x ∈ Submodule.span ℝ ({d•y-c•x} : Set V) :=
      he ▸ Submodule.mem_span_singleton_self _
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hm
    have hzero : (a-k*c)•x+(k*d-b)•y=0 := by
      calc
        _ = k•(d•y-c•x)-(b•y-a•x) := by module
        _ = 0 := by rw [hk, sub_self]
    obtain ⟨ha0,hb0⟩ := hrow _ _ hzero
    have hac : k*c=a := by linarith
    have hbd : k*d=b := by linarith
    calc
      a*d = (k*c)*d := by rw [hac]
      _ = c*(k*d) := by ring
      _ = c*b := by rw [hbd]
  · intro h
    exact le_antisymm (span_direction_le hc h) (span_direction_le ha h.symm)

theorem balanced_rectangle_iff_same_intersection {x y u v : V}
    (hrow : ∀ s t : ℝ, s•x+t•y=0 → s=0 ∧ t=0)
    (hu : u∉projectiveLine x y) (hv : v∉projectiveLine x y)
    {a b c d : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
    (projectiveLine x y ⊓ projectiveLine (u-a•x) (u-b•y) =
      projectiveLine x y ⊓ projectiveLine (v-c•x) (v-d•y)) ↔ a*d=c*b := by
  rw [row_line_intersection hu, row_line_intersection hv]
  exact row_direction_eq_iff hrow ha hc

theorem balanced_rectangle_iff_concurrent {x y u v : V}
    (hrow : ∀ s t : ℝ, s•x+t•y=0 → s=0 ∧ t=0)
    (hu : u∉projectiveLine x y) (hv : v∉projectiveLine x y)
    {a b c d : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
    (∃ z : V, z≠0 ∧ z∈projectiveLine x y ∧
      z∈projectiveLine (u-a•x) (u-b•y) ∧ z∈projectiveLine (v-c•x) (v-d•y)) ↔ a*d=c*b := by
  constructor
  · rintro ⟨z,hz,hRow,hU,hV⟩
    have zu : z∈Submodule.span ℝ ({b•y-a•x} : Set V) :=
      row_line_intersection hu a b ▸ (show z∈projectiveLine x y ⊓
        projectiveLine (u-a•x) (u-b•y) from ⟨hRow,hU⟩)
    have zv : z∈Submodule.span ℝ ({d•y-c•x} : Set V) :=
      row_line_intersection hv c d ▸ (show z∈projectiveLine x y ⊓
        projectiveLine (v-c•x) (v-d•y) from ⟨hRow,hV⟩)
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp zu
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp zv
    have hr0 : r≠0 := by intro he; simp [he] at hr; exact hz hr.symm
    have hs0 : s≠0 := by intro he; simp [he] at hs; exact hz hs.symm
    have left : Submodule.span ℝ ({z} : Set V) = Submodule.span ℝ ({b•y-a•x} : Set V) := by
      rw [← hr]
      exact Submodule.span_singleton_smul_eq (R:=ℝ) (isUnit_iff_ne_zero.mpr hr0) _
    have right : Submodule.span ℝ ({z} : Set V) = Submodule.span ℝ ({d•y-c•x} : Set V) := by
      rw [← hs]
      exact Submodule.span_singleton_smul_eq (R:=ℝ) (isUnit_iff_ne_zero.mpr hs0) _
    exact (row_direction_eq_iff hrow ha hc).mp (left.symm.trans right)
  · intro h
    let z := b•y-a•x
    have hz0 : z≠0 := by
      intro hzero
      have hsum : (-a)•x+b•y=0 := by
        calc
          _ = z := by dsimp [z]; module
          _ = 0 := hzero
      exact ha (neg_eq_zero.mp (hrow _ _ hsum).1)
    have hmem : z∈Submodule.span ℝ ({b•y-a•x} : Set V) :=
      Submodule.mem_span_singleton_self _
    have hu' : z∈projectiveLine x y ⊓ projectiveLine (u-a•x) (u-b•y) := by
      rw [row_line_intersection hu]
      exact hmem
    have hv' : z∈projectiveLine x y ⊓ projectiveLine (v-c•x) (v-d•y) := by
      rw [row_line_intersection hv, ← (row_direction_eq_iff hrow ha hc).mpr h]
      exact hmem
    exact ⟨z,hz0,hu'.1,hu'.2,hv'.2⟩

#print axioms line_scaled
#print axioms row_line_intersection
#print axioms row_direction_eq_iff
#print axioms balanced_rectangle_iff_same_intersection
#print axioms balanced_rectangle_iff_concurrent

end Erdos101ProjectiveRectangles
