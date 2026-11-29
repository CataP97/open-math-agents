import AffineAlphabet

/-! The bound for finite families of actual affine lines. -/

namespace Erdos101FourAlphabet
open scoped Classical

def pointAt {ι : Type*} (a v : ι → ℝ) (t : ℝ) : ι → ℝ :=
  fun i => a i+t*v i

private lemma active_coordinate {ι : Type*} {v : ι → ℝ} (hv : v ≠ 0) : ∃ i, v i≠0 := by
  by_contra! h
  exact hv (funext h)

private lemma recover_time {ι : Type*} (a v : ι → ℝ) {i : ι} (hv : v i≠0) (t : ℝ) :
    (pointAt a v t i-a i)/v i=t := by
  change (a i+t*v i-a i)/v i=t
  rw [show a i+t*v i-a i=t*v i by ring,mul_div_cancel_right₀ _ hv]

/-- A nonconstant affine line has at most four marks in the product. -/
theorem four_alphabet_slice_bound {ι : Type*} (S : Finset (ι → ℝ))
    (cap : ∀ i, (S.image (fun x => x i)).card≤4)
    (a v : ι → ℝ) (hv : v≠0) :
    (S.filter (fun x => x∈Set.range (pointAt a v))).card≤4 := by
  classical
  obtain ⟨i,vi⟩ := active_coordinate hv
  let U := S.filter (fun x => x∈Set.range (pointAt a v))
  have into : Set.MapsTo (fun x : ι → ℝ => x i) ↑U ↑(S.image (fun x => x i)) :=
    fun x hx => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1
  have inj : Set.InjOn (fun x : ι → ℝ => x i) ↑U := by
    intro x hx y hy same
    obtain ⟨t,rfl⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨s,rfl⟩ := (Finset.mem_filter.mp hy).2
    change a i+t*v i=a i+s*v i at same
    have ts := mul_right_cancel₀ vi (add_left_cancel same)
    rw [ts]
  exact (Finset.card_le_card_of_injOn _ into inj).trans (cap i)

private lemma present_four {ι : Type*} (Q : Finset (ι → ℝ)) (four : Q.card=4)
    (a v : ι → ℝ) (hv : v≠0) (sub : ∀ p∈Q, p∈Set.range (pointAt a v)) :
    AffineFour Q := by
  classical
  obtain ⟨i,vi⟩ := active_coordinate hv
  let time (p : ι → ℝ) : ℝ := (p i-a i)/v i
  have recover (p : ι → ℝ) (hp : p∈Q) : pointAt a v (time p)=p := by
    obtain ⟨t,rfl⟩ := sub p hp
    change pointAt a v ((pointAt a v t i-a i)/v i)=pointAt a v t
    rw [recover_time _ _ vi]
  have inj : Set.InjOn time ↑Q := by
    intro p hp q hq eq
    calc
      p = pointAt a v (time p) := (recover p hp).symm
      _ = q := by rw [eq,recover q hq]
  let values := Q.image time
  have card : values.card=4 := (Finset.card_image_of_injOn inj).trans four
  let sorted := values.orderEmbOfFin card
  refine ⟨a,v,hv,sorted,sorted.strictMono,?_⟩
  intro x
  constructor
  · intro hx
    have h : time x∈values := Finset.mem_image_of_mem _ hx
    have ht : time x∈Set.range sorted := by
      rw [Finset.range_orderEmbOfFin]
      exact h
    obtain ⟨j,eq⟩ := ht
    refine ⟨j,?_⟩
    change pointAt a v (sorted j)=x
    rw [eq,recover x hx]
  · intro hx
    obtain ⟨j,rfl⟩ := hx
    obtain ⟨p,pm,eq⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem values card j)
    change pointAt a v (sorted j) ∈ Q
    change time p = sorted j at eq
    rwa [←eq,recover p pm]

/-- The range of a line presentation is determined by any two different
points in it. -/
theorem range_from_pair {ι : Type*} {a v p q : ι → ℝ}
    (hp : p∈Set.range (pointAt a v)) (hq : q∈Set.range (pointAt a v)) (neq : p≠q) :
    Set.range (pointAt a v) = Set.range (pointAt p (q-p)) := by
  obtain ⟨t,ht⟩ := hp
  obtain ⟨u,hu⟩ := hq
  have delta : u-t≠0 := by
    intro e
    have ut := sub_eq_zero.mp e
    rw [ut,ht] at hu
    exact neq hu
  ext x
  constructor
  · rintro ⟨s,rfl⟩
    refine ⟨(s-t)/(u-t),?_⟩
    funext i
    simp only [pointAt,Pi.sub_apply]
    rw [←congrFun ht i,←congrFun hu i]
    simp only [pointAt]
    field_simp [delta]
    ring
  · rintro ⟨s,rfl⟩
    refine ⟨t+s*(u-t),?_⟩
    funext i
    simp only [pointAt,Pi.sub_apply]
    rw [←congrFun ht i,←congrFun hu i]
    simp only [pointAt]
    ring

/-- Distinct marked lines determine distinct four-point supports. -/
theorem affine_line_supports {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset (ι → ℝ)) (T : Finset (Set (ι → ℝ)))
    (cap : ∀ i, (S.image (fun x => x i)).card≤4)
    (lines : ∀ L∈T, ∃ a v : ι → ℝ, v≠0 ∧ L=Set.range (pointAt a v))
    (rich : ∀ L∈T, 4≤(S.filter (fun p => p∈L)).card) :
    ∃ Q : Finset (Finset (ι → ℝ)),
      Q.card = T.card ∧ (∀ K∈Q, K ⊆ S) ∧ (∀ K∈Q, AffineFour K) := by
  classical
  let trace (L : Set (ι → ℝ)) := S.filter (fun p => p∈L)
  let Q := T.image trace
  have inj : Set.InjOn trace ↑T := by
    intro L lm M mm same
    obtain ⟨a,v,_,hL⟩ := lines L lm
    obtain ⟨b,w,_,hM⟩ := lines M mm
    obtain ⟨p,q,hp,hq,ne⟩ := Finset.one_lt_card_iff.mp ((by decide : 1<4).trans_le (rich L lm))
    have pL : p∈L := (Finset.mem_filter.mp hp).2
    have qL : q∈L := (Finset.mem_filter.mp hq).2
    have pl : p∈trace L := hp
    have ql : q∈trace L := hq
    have pm : p∈trace M := by rw [← same]; exact pl
    have qm : q∈trace M := by rw [← same]; exact ql
    have pM : p∈M := (Finset.mem_filter.mp pm).2
    have qM : q∈M := (Finset.mem_filter.mp qm).2
    rw [hL] at pL qL
    rw [hM] at pM qM
    exact hL.trans ((range_from_pair pL qL ne).trans (range_from_pair pM qM ne).symm) |>.trans hM.symm
  have card : Q.card=T.card := Finset.card_image_of_injOn inj
  have sub : ∀ K∈Q, K⊆S := by
    intro K hk
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.filter_subset _ _
  have affine : ∀ K∈Q, AffineFour K := by
    intro K hk
    obtain ⟨L,HL,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨a,v,hv,eq⟩ := lines L HL
    have h := rich L HL
    have up : (trace L).card≤4 := by
      dsimp only [trace]
      rw [eq]
      exact four_alphabet_slice_bound S cap a v hv
    apply present_four (trace L) (le_antisymm up h) a v hv
    intro p hp
    exact eq ▸ (Finset.mem_filter.mp hp).2
  exact ⟨Q, card, sub, affine⟩

/-- If each coordinate assumes at most four values on S, every finite family
of distinct affine lines containing four marks has cardinality at most
half of |S| times its integer square root. -/
theorem four_alphabet_affine_lines {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset (ι → ℝ)) (T : Finset (Set (ι → ℝ)))
    (cap : ∀ i, (S.image (fun x => x i)).card≤4)
    (lines : ∀ L∈T, ∃ a v : ι → ℝ, v≠0 ∧ L=Set.range (pointAt a v))
    (rich : ∀ L∈T, 4≤(S.filter (fun p => p∈L)).card) :
    2*T.card ≤ S.card*Nat.sqrt S.card := by
  obtain ⟨Q, card, sub, affine⟩ := affine_line_supports S T cap lines rich
  rw [←card]
  exact four_alphabet_support_bound S Q cap sub affine

end Erdos101FourAlphabet

#print axioms Erdos101FourAlphabet.four_alphabet_slice_bound
#print axioms Erdos101FourAlphabet.range_from_pair
#print axioms Erdos101FourAlphabet.four_alphabet_affine_lines
#print axioms Erdos101FourAlphabet.affine_line_supports
