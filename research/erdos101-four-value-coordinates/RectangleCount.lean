import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

/-! A square-root bound for rectangles with a diagonal sum relation. -/

namespace Erdos101FourAlphabet
open scoped BigOperators

@[ext]
structure Rectangle (G : Type*) where
  a : G
  d : G
  b : G
  c : G
  deriving DecidableEq

def Rectangle.Valid {G : Type*} [AddCommGroup G] (code : G → ℕ)
    (S : Finset (G × G)) (R : Rectangle G) : Prop :=
  R.a ≠ R.d ∧ code R.b < code R.c ∧ R.a + R.d = R.b + R.c ∧
    (R.a,R.b) ∈ S ∧ (R.a,R.c) ∈ S ∧ (R.d,R.b) ∈ S ∧ (R.d,R.c) ∈ S

/-- The oriented rectangles in a finite support use at most one square-root
budget for each point. The required diagonal equation is symmetric in the rows. -/
theorem rectangle_count {G : Type*} [AddCommGroup G] [DecidableEq G]
    (code : G → ℕ) (S : Finset (G × G)) (R : Finset (Rectangle G))
    (valid : ∀ x∈R, x.Valid code S) :
    R.card ≤ S.card * Nat.sqrt S.card := by
  classical
  let t := Nat.sqrt S.card
  let row (a : G) := S.filter (fun x => x.1 = a)
  let light (a : G) := (row a).card ≤ t
  let L := S.filter (fun x => light x.1)
  let H := S.filter (fun x => ¬ light x.1)
  let X := (S.image Prod.fst).filter (fun a => ¬ light a)
  have hx : X.card ≤ t := by
    have weighted : (t+1)*X.card ≤ S.card := calc
      _ = ∑ _ ∈ X, (t+1) := by simp [Nat.mul_comm]
      _ ≤ ∑ a ∈ X, (row a).card := Finset.sum_le_sum (fun a ha => by
        have h := (Finset.mem_filter.mp ha).2
        change ¬ (row a).card ≤ t at h
        omega)
      _ ≤ ∑ a ∈ S.image Prod.fst, (row a).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ = S.card := (Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
        (fun x hx => Finset.mem_image_of_mem _ hx)).symm
    by_contra! many
    have low := Nat.mul_le_mul_left (t+1) (Nat.succ_le_of_lt many)
    have up : S.card < (t+1)*(t+1) := by
      simpa only [Nat.succ_eq_add_one, pow_two, t] using Nat.lt_succ_sqrt' S.card
    exact (not_lt_of_ge (low.trans weighted)) up
  let RL := R.filter (fun x => light x.a ∨ light x.d)
  let RH := R.filter (fun x => ¬ (light x.a ∨ light x.d))
  let P := L.sigma (fun y => row y.1)
  let f (x : Rectangle G) : Sigma (fun _ : G × G => G × G) :=
    if light x.a then ⟨(x.a,x.b),(x.a,x.c)⟩ else ⟨(x.d,x.c),(x.d,x.b)⟩
  have put : Set.MapsTo f ↑RL ↑P := by
    intro x h
    obtain ⟨mem, hl⟩ := Finset.mem_filter.mp h
    obtain ⟨_,_,_,hab,hac,hdb,hdc⟩ := valid x mem
    by_cases ha : light x.a
    · simp only [f, if_pos ha]
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hab,ha⟩,
        Finset.mem_filter.mpr ⟨hac,rfl⟩⟩
    · simp only [f, if_neg ha]
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hdc,hl.resolve_left ha⟩,
        Finset.mem_filter.mpr ⟨hdb,rfl⟩⟩
  have unique : Set.InjOn f ↑RL := by
    intro x hX y hY same
    obtain ⟨_,ox,ex,_⟩ := valid x (Finset.mem_filter.mp hX).1
    obtain ⟨_,oy,ey,_⟩ := valid y (Finset.mem_filter.mp hY).1
    have fst := congrArg (fun s : Sigma (fun _ : G × G => G × G) => s.1.1) same
    have col := congrArg (fun s : Sigma (fun _ : G × G => G × G) => s.1.2) same
    have other := congrArg (fun s : Sigma (fun _ : G × G => G × G) => s.2.2) same
    by_cases xa : light x.a <;> by_cases ya : light y.a
    · simp only [f,if_pos xa,if_pos ya] at fst col other
      have right : x.d = y.d := by
        apply add_left_cancel (a := y.a)
        rw [← fst,ex,fst,col,other,ey]
      ext <;> assumption
    · simp only [f,if_pos xa,if_neg ya] at col other
      rw [col,other] at ox
      exact (not_lt_of_ge oy.le ox).elim
    · simp only [f,if_neg xa,if_pos ya] at col other
      rw [←col,←other] at oy
      exact (not_lt_of_ge ox.le oy).elim
    · simp only [f,if_neg xa,if_neg ya] at fst col other
      have left : x.a = y.a := by
        apply add_right_cancel (b := y.d)
        rw [← fst,ex,fst,col,other,ey]
      ext <;> assumption
  have lightBound : RL.card ≤ L.card*t :=
    (Finset.card_le_card_of_injOn f put unique).trans (by
      rw [Finset.card_sigma]
      calc
        _ ≤ ∑ _ ∈ L, t := Finset.sum_le_sum (fun y hy => (Finset.mem_filter.mp hy).2)
        _ = _ := by simp)
  let g (x : Rectangle G) : (G × G) × G := ((x.a,x.b),x.d)
  have gh : Set.MapsTo g ↑RH ↑(H ×ˢ X) := by
    intro x h
    obtain ⟨mem,hl⟩ := Finset.mem_filter.mp h
    obtain ⟨_,_,_,hab,_,hdb,_⟩ := valid x mem
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hab,fun ha => hl (Or.inl ha)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem Prod.fst hdb,fun hd => hl (Or.inr hd)⟩⟩
  have gi : Set.InjOn g ↑RH := by
    intro x hX y hY same
    obtain ⟨_,_,ex,_⟩ := valid x (Finset.mem_filter.mp hX).1
    obtain ⟨_,_,ey,_⟩ := valid y (Finset.mem_filter.mp hY).1
    have aa : x.a = y.a := congrArg (fun p : (G × G) × G => p.1.1) same
    have bb : x.b = y.b := congrArg (fun p : (G × G) × G => p.1.2) same
    have dd : x.d = y.d := congrArg Prod.snd same
    have cc : x.c = y.c := by
      apply add_left_cancel (a := x.b)
      rw [←ex,aa,dd,ey,bb]
    ext <;> assumption
  have heavyBound : RH.card ≤ H.card*t :=
    (Finset.card_le_card_of_injOn g gh gi).trans (by
      rw [Finset.card_product]
      exact Nat.mul_le_mul_left _ hx)
  have support : L.card + H.card = S.card := Finset.card_filter_add_card_filter_not _
  have rectangles : RL.card + RH.card = R.card := Finset.card_filter_add_card_filter_not _
  calc
    R.card = RL.card + RH.card := rectangles.symm
    _ ≤ L.card*t + H.card*t := Nat.add_le_add lightBound heavyBound
    _ = S.card * Nat.sqrt S.card := by rw [← Nat.add_mul,support]

end Erdos101FourAlphabet

#print axioms Erdos101FourAlphabet.rectangle_count
