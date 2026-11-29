import FourSymbols
import Mathlib.Data.Finset.Sort

/-! Arbitrary coordinate alphabets of size at most four, with affine line parameters. -/

namespace Erdos101FourAlphabet
open scoped Classical

noncomputable def rankValue (A : Finset ℝ) (cap : A.card ≤ 4) (x : ℝ) : Fin 4 :=
  if h : x ∈ A then Fin.castLE cap ((A.orderIsoOfFin rfl).symm ⟨x,h⟩) else 0

lemma rankValue_lt {A : Finset ℝ} {cap : A.card ≤ 4} {x y : ℝ} (hx : x∈A) (hy : y∈A) :
    rankValue A cap x < rankValue A cap y ↔ x<y := by
  rw [rankValue,dif_pos hx,rankValue,dif_pos hy]
  exact ((A.orderIsoOfFin rfl).symm.lt_iff_lt).trans Iff.rfl

lemma rankValue_injOn {A : Finset ℝ} (cap : A.card ≤ 4) :
    Set.InjOn (rankValue A cap) ↑A := by
  intro x hx y hy h
  apply le_antisymm
  · by_contra! lt
    have l := (rankValue_lt (cap := cap) hy hx).mpr lt
    rw [h] at l
    exact (lt_irrefl _) l
  · by_contra! lt
    have l := (rankValue_lt (cap := cap) hx hy).mpr lt
    rw [h] at l
    exact (lt_irrefl _) l

private lemma strictly_increasing_four {f : Fin 4 → Fin 4} (h : StrictMono f) : f = id := by
  have h01 : (f 0).val < (f 1).val := h (by decide)
  have h12 : (f 1).val < (f 2).val := h (by decide)
  have h23 : (f 2).val < (f 3).val := h (by decide)
  have bound := (f 3).isLt
  funext j
  fin_cases j
  · apply Fin.ext; change (f 0).val=0; omega
  · apply Fin.ext; change (f 1).val=1; omega
  · apply Fin.ext; change (f 2).val=2; omega
  · apply Fin.ext; change (f 3).val=3; omega

private lemma strictly_decreasing_four {f : Fin 4 → Fin 4} (h : StrictAnti f) : f = Fin.rev := by
  have mono : StrictMono (fun j => f (Fin.rev j)) := fun _ _ lt =>
    h (Fin.rev_lt_rev.mpr lt)
  have eq := strictly_increasing_four mono
  funext i
  have atRev := congrFun eq (Fin.rev i)
  simpa only [Fin.rev_rev,id_eq] using atRev

/-- Rank symbols along an affine line are constant, rising, or falling. -/
theorem affine_coordinate_word {A : Finset ℝ} (cap : A.card ≤ 4) (x v : ℝ)
    {time : Fin 4 → ℝ} (timeMono : StrictMono time) (mem : ∀ j, x + time j*v ∈ A) :
    WordValid (fun j => rankValue A cap (x + time j*v)) := by
  rcases lt_trichotomy v 0 with neg|rfl|pos
  · refine Or.inr (Or.inr (strictly_decreasing_four (fun i j lt => ?_)))
    apply (rankValue_lt (cap:=cap) (mem j) (mem i)).mpr
    linarith only [mul_lt_mul_of_neg_right (timeMono lt) neg]
  · exact Or.inl (fun j => by simp)
  · refine Or.inr (Or.inl (strictly_increasing_four (fun i j lt => ?_)))
    apply (rankValue_lt (cap:=cap) (mem i) (mem j)).mpr
    linarith only [mul_lt_mul_of_pos_right (timeMono lt) pos]

/-- A four-point support on an injectively parametrized affine line. -/
def AffineFour {ι : Type*} (Q : Finset (ι → ℝ)) : Prop :=
  ∃ x v : ι → ℝ, v ≠ 0 ∧ ∃ time : Fin 4 → ℝ, StrictMono time ∧
    ∀ p, p∈Q ↔ ∃ j : Fin 4, (fun i => x i+time j*v i)=p

private lemma turn_range {α : Type*} [DecidableEq α] (f : Fin 4 → α) :
    Finset.univ.image (fun j : Fin 4 => f j.rev) = Finset.univ.image f := by
  ext x
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j.rev)
  · intro h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨j.rev,Finset.mem_univ _,by simp⟩

/-- Rank and orient a finite family of affine four-point supports. -/
theorem affine_rank_words {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset (ι → ℝ)) (T : Finset (Finset (ι → ℝ)))
    (cap : ∀ i, (S.image (fun x => x i)).card ≤ 4)
    (sub : ∀ Q∈T, Q⊆S) (aff : ∀ Q∈T, AffineFour Q) :
    ∃ (S' : Finset (ι → Fin 4)) (Q : Finset (Fin 4 → ι → Fin 4))
        (code : (ι → Fin 4) → ℕ),
      S'.card = S.card ∧ Q.card = T.card ∧
      (∀ w∈Q, ∀ i, WordValid (fun j => w j i)) ∧
      (∀ w∈Q, code (w 0) < code (w 3)) ∧ (∀ w∈Q, ∀ j, w j∈S') := by
  classical
  let A (i : ι) := S.image (fun x => x i)
  let ρ (x : ι → ℝ) (i : ι) := rankValue (A i) (cap i) (x i)
  let code (w : ι → Fin 4) := (Fintype.equivFin (ι → Fin 4) w).val
  have rhoInj : Set.InjOn ρ ↑S := by
    intro x hx y hy eq
    funext i
    exact rankValue_injOn (cap i) (Finset.mem_image_of_mem _ hx)
      (Finset.mem_image_of_mem _ hy) (congrFun eq i)
  have codeInj : Function.Injective code := fun _ _ e =>
    (Fintype.equivFin (ι → Fin 4)).injective (Fin.ext e)
  have witness (K : {Q // Q∈T}) : ∃ V : Fin 4 → ι → Fin 4,
      (∀ i, WordValid (fun j => V j i)) ∧ code (V 0) < code (V 3) ∧
      (∀ j, V j ∈ S.image ρ) ∧ Finset.univ.image V = K.val.image ρ := by
    obtain ⟨x,v,vn,time,mono,form⟩ := aff K.val K.property
    let orig (j : Fin 4) (i : ι) := x i + time j * v i
    let W (j : Fin 4) := ρ (orig j)
    have inK (j : Fin 4) : orig j∈K.val := (form _).mpr ⟨j,rfl⟩
    have inS (j : Fin 4) : orig j∈S := sub K.val K.property (inK j)
    have ww (i : ι) : WordValid (fun j => W j i) :=
      affine_coordinate_word (cap i) (x i) (v i) mono
        (fun j => Finset.mem_image_of_mem _ (inS j))
    have important : W 0 ≠ W 3 := by
      intro equal
      have eo := rhoInj (inS 0) (inS 3) equal
      obtain ⟨i,vi⟩ : ∃ i, v i ≠ 0 := by
        by_contra! no
        exact vn (funext no)
      have coord := congrFun eo i
      have tt : time 0 < time 3 := mono (by decide)
      have constraint : (time 0-time 3)*v i=0 := by
        dsimp only [orig] at coord
        linear_combination coord
      exact (mul_ne_zero (sub_ne_zero.mpr tt.ne) vi) constraint
    have wMem (j : Fin 4) : W j∈ S.image ρ := Finset.mem_image_of_mem _ (inS j)
    have range : Finset.univ.image W = K.val.image ρ := by
      ext y
      constructor
      · intro hy
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_image.mpr ⟨orig j,inK j,rfl⟩
      · intro hy
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨j,hj⟩ := (form p).mp hp
        exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,congrArg ρ hj⟩
    rcases lt_or_gt_of_ne (fun e => important (codeInj e)) with forward|backward
    · exact ⟨W,ww,forward,wMem,range⟩
    refine ⟨turn W,fun i => valid_turn (ww i),?_,fun j => wMem j.rev,?_⟩
    · have rev0 : (0:Fin 4).rev=3 := by decide
      have rev3 : (3:Fin 4).rev=0 := by decide
      simpa only [turn,rev0,rev3] using backward
    · exact (turn_range W).trans range
  choose V words orientation mem ranges using witness
  let Q := T.attach.image V
  have unique : Function.Injective V := by
    intro a b same
    have im : a.val.image ρ = b.val.image ρ := by rw [← ranges a,← ranges b,same]
    apply Subtype.ext
    ext z
    constructor
    · intro zm
      have img := Finset.mem_image_of_mem ρ zm
      rw [im] at img
      obtain ⟨y,ym,eq⟩ := Finset.mem_image.mp img
      have same := rhoInj (sub b.val b.property ym) (sub a.val a.property zm) eq
      exact same ▸ ym
    · intro zm
      have img := Finset.mem_image_of_mem ρ zm
      rw [←im] at img
      obtain ⟨y,ym,eq⟩ := Finset.mem_image.mp img
      have same := rhoInj (sub a.val a.property ym) (sub b.val b.property zm) eq
      exact same ▸ ym
  have Qcard : Q.card = T.card := by rw [Finset.card_image_of_injective _ unique,Finset.card_attach]
  have Scard : (S.image ρ).card = S.card := Finset.card_image_of_injOn rhoInj
  have all (w : Fin 4 → ι → Fin 4) (hw : w∈Q) :
      (∀ i, WordValid (fun j => w j i)) ∧ code (w 0)<code (w 3) ∧ ∀ j, w j∈S.image ρ := by
    obtain ⟨K,_,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨words K,orientation K,mem K⟩
  exact ⟨S.image ρ, Q, code, Scard, Qcard,
    (fun w hw => (all w hw).1), (fun w hw => (all w hw).2.1), (fun w hw => (all w hw).2.2)⟩

/-- A family of four-point line supports in a four-alphabet product has at
most half the point count times its integer square root. -/
theorem four_alphabet_support_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset (ι → ℝ)) (T : Finset (Finset (ι → ℝ)))
    (cap : ∀ i, (S.image (fun x => x i)).card ≤ 4)
    (sub : ∀ Q∈T, Q⊆S) (aff : ∀ Q∈T, AffineFour Q) :
    2*T.card ≤ S.card * Nat.sqrt S.card := by
  obtain ⟨S', Q, code, Scard, Qcard, good, ordered, mem⟩ := affine_rank_words S T cap sub aff
  have bound := unoriented_words_count S' Q code good ordered mem
  rwa [Qcard, Scard] at bound

end Erdos101FourAlphabet

#print axioms Erdos101FourAlphabet.affine_coordinate_word
#print axioms Erdos101FourAlphabet.four_alphabet_support_bound
#print axioms Erdos101FourAlphabet.affine_rank_words
