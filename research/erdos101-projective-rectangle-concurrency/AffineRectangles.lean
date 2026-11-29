import ProjectiveRectangle

/-! The intersection test on affine point triples and its geometric nondegeneracy. -/

namespace Erdos101ProjectiveRectangles

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def homogeneousLift (x : V) : ℝ × V := (1,x)

theorem homogeneous_pair_independent {x y : V} (hxy : x≠y) :
    ∀ a b : ℝ, a•homogeneousLift x+b•homogeneousLift y=0 → a=0 ∧ b=0 := by
  intro a b h
  have hf := congrArg Prod.fst h
  change a*1+b*1=0 at hf
  have hs := congrArg Prod.snd h
  change a•x+b•y=0 at hs
  have hb : b= -a := by linarith
  have hz : a•(x-y)=0 := by
    calc
      _ = a•x+b•y := by rw [hb]; module
      _ = 0 := hs
  have ha := (smul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hxy)
  exact ⟨ha,by linarith⟩

theorem affine_point_off_homogeneous_line {x y z : V} (hz : z∉line[ℝ,x,y]) :
    homogeneousLift z ∉ projectiveLine (homogeneousLift x) (homogeneousLift y) := by
  intro h
  obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp h
  have hf := congrArg Prod.fst hab
  change a*1+b*1=1 at hf
  have hv := congrArg Prod.snd hab
  change a•x+b•y=z at hv
  have hm := AffineMap.lineMap_mem_affineSpan_pair (k:=ℝ) b x y
  rw [AffineMap.lineMap_apply_module, show 1-b=a by linarith, hv] at hm
  exact hz hm

private theorem homogeneous_difference {x y z : V} {a : ℝ} (h : z=a•x+(1-a)•y) :
    homogeneousLift z-a•homogeneousLift x=(1-a)•homogeneousLift y := by
  apply Prod.ext
  · change 1-a*1=(1-a)*1
    ring
  · change z-a•x=(1-a)•y
    rw [h]
    module

private theorem normalized_anchor_line {x y z w₁ w₂ : V} {a b : ℝ}
    (ha : a≠1) (hb : b≠1) (h₁ : z=a•x+(1-a)•w₁) (h₂ : z=b•y+(1-b)•w₂) :
    projectiveLine (homogeneousLift z-a•homogeneousLift x) (homogeneousLift z-b•homogeneousLift y) =
      projectiveLine (homogeneousLift w₁) (homogeneousLift w₂) := by
  rw [homogeneous_difference h₁, homogeneous_difference h₂]
  exact line_scaled _ _ (sub_ne_zero.mpr ha.symm) (sub_ne_zero.mpr hb.symm)

theorem affine_rectangle_balance_iff_same_intersection
    {x y z₁ z₂ w₁₁ w₂₁ w₁₂ w₂₂ : V} (hxy : x≠y)
    (hz₁ : z₁∉line[ℝ,x,y]) (hz₂ : z₂∉line[ℝ,x,y])
    {a b c d : ℝ} (ha : a≠0) (hc : c≠0) (ha₁ : a≠1) (hb₁ : b≠1) (hc₁ : c≠1) (hd₁ : d≠1)
    (h₁₁ : z₁=a•x+(1-a)•w₁₁) (h₂₁ : z₁=b•y+(1-b)•w₂₁)
    (h₁₂ : z₂=c•x+(1-c)•w₁₂) (h₂₂ : z₂=d•y+(1-d)•w₂₂) :
    (projectiveLine (homogeneousLift x) (homogeneousLift y) ⊓
      projectiveLine (homogeneousLift w₁₁) (homogeneousLift w₂₁) =
     projectiveLine (homogeneousLift x) (homogeneousLift y) ⊓
      projectiveLine (homogeneousLift w₁₂) (homogeneousLift w₂₂)) ↔ a*d=c*b := by
  rw [← normalized_anchor_line ha₁ hb₁ h₁₁ h₂₁, ← normalized_anchor_line hc₁ hd₁ h₁₂ h₂₂]
  exact balanced_rectangle_iff_same_intersection (homogeneous_pair_independent hxy)
    (affine_point_off_homogeneous_line hz₁) (affine_point_off_homogeneous_line hz₂) ha hc

open Finset

theorem common_column_off_baseline {S : Finset V} {T : Finset (S × S × S)}
    (hinj : (T : Set (S × S × S)).InjOn (fun e => line[ℝ,(e.1:V),(e.2.1:V)]))
    {e f : S × S × S} (he : e∈T) (hf : f∈T) (hrows : e.1≠f.1)
    (hcols : e.2.2=f.2.2) (heNe : e.1≠e.2.2) (hfNe : f.1≠f.2.2)
    (heLine : (e.2.2:V)∈line[ℝ,(e.1:V),(e.2.1:V)])
    (hfLine : (f.2.2:V)∈line[ℝ,(f.1:V),(f.2.1:V)]) :
    (e.2.2:V)∉line[ℝ,(e.1:V),(f.1:V)] := by
  intro hz
  have en : (e.2.2:V)≠(e.1:V) := fun h => heNe (Subtype.ext h.symm)
  have fn : (f.2.2:V)≠(f.1:V) := fun h => hfNe (Subtype.ext h.symm)
  have eSupport := affineSpan_pair_eq_of_right_mem_of_ne heLine en
  have fSupport := affineSpan_pair_eq_of_right_mem_of_ne hfLine fn
  have eBaseline := affineSpan_pair_eq_of_right_mem_of_ne hz en
  have fcol : (f.2.2:V)∈line[ℝ,(e.1:V),(f.1:V)] := by rw [←hcols]; exact hz
  have fBaseline := affineSpan_pair_eq_of_mem_of_mem_of_ne
    (right_mem_affineSpan_pair _ _ _) fcol fn.symm
  have hsame : line[ℝ,(e.1:V),(e.2.1:V)] = line[ℝ,(f.1:V),(f.2.1:V)] :=
    (eSupport.symm.trans eBaseline).trans (fSupport.symm.trans fBaseline).symm
  exact hrows (congrArg Prod.fst (hinj he hf hsame))

#print axioms homogeneous_pair_independent
#print axioms affine_point_off_homogeneous_line
#print axioms affine_rectangle_balance_iff_same_intersection
#print axioms common_column_off_baseline

end Erdos101ProjectiveRectangles
