import RectangleCount
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.Rev

/-! Two binary coordinates for each four-symbol coordinate. -/

namespace Erdos101FourAlphabet
open scoped BigOperators

def high (x : Fin 4) : ZMod 2 := if x.val < 2 then 0 else 1
def low (x : Fin 4) : ZMod 2 := if x.val = 1 ∨ x.val = 2 then 1 else 0

def WordValid (f : Fin 4 → Fin 4) : Prop :=
  (∀ j, f j = f 0) ∨ f = id ∨ f = Fin.rev

private def BitFacts (f : Fin 4 → Fin 4) : Prop :=
  high (f 0) = high (f 1) ∧ high (f 2) = high (f 3) ∧
    low (f 0) = low (f 3) ∧ low (f 1) = low (f 2) ∧
    high (f 0) + high (f 3) = low (f 0) + low (f 1) ∧
    (low (f 0)).val ≤ (low (f 1)).val ∧
    (f 0 ≠ f 3 → high (f 0) ≠ high (f 3) ∧ (low (f 0)).val < (low (f 1)).val)

private lemma constant_facts : ∀ x : Fin 4, BitFacts (fun _ => x) := by unfold BitFacts; decide +kernel
private lemma rising_facts : BitFacts id := by unfold BitFacts; decide +kernel
private lemma falling_facts : BitFacts Fin.rev := by unfold BitFacts; decide +kernel

private lemma bits (f : Fin 4 → Fin 4) (h : WordValid f) : BitFacts f := by
  rcases h with h|rfl|rfl
  · have fixed : f = fun _ => f 0 := funext h
    exact fixed.symm ▸ constant_facts (f 0)
  · exact rising_facts
  · exact falling_facts

private lemma symbol_injective : Function.Injective (fun x => (high x,low x)) := by
  change ∀ a b : Fin 4, (high a,low a) = (high b,low b) → a = b
  decide +kernel

def encode {ι:Type*} (w : ι → Fin 4) : (ι → ZMod 2) × (ι → ZMod 2) :=
  (fun i => high (w i),fun i => low (w i))

lemma encode_injective {ι : Type*} : Function.Injective (encode (ι := ι)) := by
  intro x y h
  funext i
  apply symbol_injective
  exact congrArg (fun w : (ι → ZMod 2) × (ι → ZMod 2) => (w.1 i,w.2 i)) h

def weight {ι : Type*} [Fintype ι] (b : ι → ZMod 2) : ℕ := ∑ i, (b i).val

def rectangle {ι : Type*} (w : Fin 4 → ι → Fin 4) : Rectangle (ι → ZMod 2) :=
  ⟨(encode (w 0)).1,(encode (w 3)).1,(encode (w 0)).2,(encode (w 1)).2⟩

def corners {G : Type*} (r : Rectangle G) (j : Fin 4) : G × G :=
  ![(r.a,r.b),(r.a,r.c),(r.d,r.c),(r.d,r.b)] j

lemma encoded_corners {ι : Type*} (w : Fin 4 → ι → Fin 4)
    (good : ∀ i, WordValid (fun j => w j i)) (j : Fin 4) :
    encode (w j) = corners (rectangle w) j := by
  have first (i : ι) := (bits _ (good i)).1.symm
  have last (i : ι) := (bits _ (good i)).2.1
  have outer (i : ι) := (bits _ (good i)).2.2.1.symm
  have inner (i : ι) := (bits _ (good i)).2.2.2.1.symm
  fin_cases j
  · rfl
  · exact Prod.ext (funext first) rfl
  · exact Prod.ext (funext last) (funext inner)
  · exact Prod.ext rfl (funext outer)

lemma rectangle_injOn {ι : Type*} {T : Set (Fin 4 → ι → Fin 4)}
    (good : ∀ w ∈ T, ∀ i, WordValid (fun j => w j i)) :
    Set.InjOn rectangle T := by
  intro w hw v hv same
  funext j
  apply encode_injective
  rw [encoded_corners w (good w hw) j, same, ← encoded_corners v (good v hv) j]

lemma rectangle_valid {ι : Type*} [Fintype ι]
    (S : Finset (ι → Fin 4)) (w : Fin 4 → ι → Fin 4)
    (good : ∀ i, WordValid (fun j => w j i)) (active : w 0 ≠ w 3)
    (mem : ∀ j, w j ∈ S) :
    (rectangle w).Valid weight (S.image encode) := by
  classical
  have diff : ∃ i, w 0 i ≠ w 3 i := by
    by_contra! no
    exact active (funext no)
  obtain ⟨i,act⟩ := diff
  have cornersIn (j : Fin 4) : corners (rectangle w) j ∈ S.image encode := by
    rw [← encoded_corners w good]
    exact Finset.mem_image_of_mem _ (mem j)
  have left : (rectangle w).a ≠ (rectangle w).d := by
    intro h
    exact ((bits _ (good i)).2.2.2.2.2.2 act).1 (congrFun h i)
  have weights : weight (rectangle w).b < weight (rectangle w).c := by
    apply Finset.sum_lt_sum
    · exact fun k _ => (bits _ (good k)).2.2.2.2.2.1
    · exact ⟨i,Finset.mem_univ i,((bits _ (good i)).2.2.2.2.2.2 act).2⟩
  have link : (rectangle w).a + (rectangle w).d = (rectangle w).b + (rectangle w).c :=
    funext (fun k => (bits _ (good k)).2.2.2.2.1)
  exact ⟨left,weights,link,cornersIn 0,cornersIn 1,cornersIn 3,cornersIn 2⟩

/-- The encoded oriented four-point lines obey the square-root bound. -/
theorem ordered_words_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset (ι → Fin 4)) (T : Finset (Fin 4 → ι → Fin 4))
    (good : ∀ w∈T, ∀ i, WordValid (fun j => w j i))
    (active : ∀ w∈T, w 0 ≠ w 3)
    (mem : ∀ w∈T, ∀ j, w j∈S) :
    T.card ≤ S.card * Nat.sqrt S.card := by
  classical
  let R := T.image rectangle
  have h : R.card = T.card := Finset.card_image_of_injOn (rectangle_injOn good)
  have h' : (S.image encode).card = S.card := Finset.card_image_of_injective _ encode_injective
  have all : ∀ r∈R, r.Valid weight (S.image encode) := by
    intro r hr
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hr
    exact rectangle_valid S w (good w hw) (active w hw) (mem w hw)
  have n := rectangle_count weight (S.image encode) R all
  rwa [h,h'] at n

def turn {ι : Type*} (w : Fin 4 → ι → Fin 4) (i : Fin 4) : ι → Fin 4 := w i.rev

lemma turn_involutive {ι : Type*} : Function.Involutive (turn (ι := ι)) := by
  intro w
  funext i
  simp [turn]

lemma valid_turn {f : Fin 4 → Fin 4} (h : WordValid f) :
    WordValid (fun j => f j.rev) := by
  rcases h with h|rfl|rfl
  · exact Or.inl fun j => (h j.rev).trans (h (0:Fin 4).rev).symm
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl (funext fun j => by simp))

/-- With a consistent choice of orientation, each line contributes two
different oriented words. -/
theorem two_orientations {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset (ι → Fin 4)) (T : Finset (Fin 4 → ι → Fin 4))
    (rank : (ι → Fin 4) → ℕ)
    (good : ∀ w∈T, ∀ i, WordValid (fun j => w j i))
    (ordered : ∀ w∈T, rank (w 0) < rank (w 3))
    (mem : ∀ w∈T, ∀ j, w j∈S) :
    ∃ U : Finset (Fin 4 → ι → Fin 4),
      U.card = 2*T.card ∧
      (∀ w∈U, ∀ i, WordValid (fun j => w j i)) ∧
      (∀ w∈U, w 0 ≠ w 3) ∧ (∀ w∈U, ∀ j, w j∈S) := by
  classical
  let U := T ∪ T.image turn
  have sep : Disjoint T (T.image turn) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    have a := ordered _ hx
    have b := ordered _ hw
    have rev0 : (0 : Fin 4).rev = 3 := by decide
    have rev3 : (3 : Fin 4).rev = 0 := by decide
    simp only [turn,rev0,rev3] at a
    exact (not_lt_of_ge b.le) a
  have size : U.card = 2*T.card := by
    rw [Finset.card_union_of_disjoint sep,Finset.card_image_of_injective _ turn_involutive.injective]
    omega
  have allGood (w : Fin 4 → ι → Fin 4) (hw : w∈U) (i : ι) :
      WordValid (fun j => w j i) := by
    rcases Finset.mem_union.mp hw with h|h
    · exact good w h i
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      exact valid_turn (good v hv i)
  have active (w : Fin 4 → ι → Fin 4) (hw : w∈U) : w 0 ≠ w 3 := by
    rcases Finset.mem_union.mp hw with h|h
    · exact fun e => (lt_irrefl (rank (w 3))) (e ▸ ordered w h)
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      have rev0 : (0 : Fin 4).rev = 3 := by decide
      have rev3 : (3 : Fin 4).rev = 0 := by decide
      simp only [turn,rev0,rev3]
      exact fun e => (lt_irrefl (rank (v 0))) (e ▸ ordered v hv)
  have allMem (w : Fin 4 → ι → Fin 4) (hw : w∈U) (j : Fin 4) : w j∈S := by
    rcases Finset.mem_union.mp hw with h|h
    · exact mem w h j
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      exact mem v hv j.rev
  exact ⟨U, size, allGood, active, allMem⟩

/-- With a consistent choice of orientation, each line contributes two
different oriented words. -/
theorem unoriented_words_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset (ι → Fin 4)) (T : Finset (Fin 4 → ι → Fin 4))
    (rank : (ι → Fin 4) → ℕ)
    (good : ∀ w∈T, ∀ i, WordValid (fun j => w j i))
    (ordered : ∀ w∈T, rank (w 0) < rank (w 3))
    (mem : ∀ w∈T, ∀ j, w j∈S) :
    2*T.card ≤ S.card * Nat.sqrt S.card := by
  obtain ⟨U, size, allGood, active, allMem⟩ := two_orientations S T rank good ordered mem
  rw [←size]
  exact ordered_words_count S U allGood active allMem

end Erdos101FourAlphabet

#print axioms Erdos101FourAlphabet.encoded_corners
#print axioms Erdos101FourAlphabet.ordered_words_count
#print axioms Erdos101FourAlphabet.unoriented_words_count
#print axioms Erdos101FourAlphabet.two_orientations
