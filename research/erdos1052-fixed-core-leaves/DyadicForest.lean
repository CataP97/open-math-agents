import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation

/-! Same-shell vertices inject into terminal descendants in the simple-prime forest. -/

namespace Erdos1052FixedCoreLeaves

open Finset Relation

def Parent (S : Finset ℕ) (child parent : ℕ) : Prop :=
  child ∈ S ∧ parent ∈ S ∧ child ∣ parent+1

def Terminal (S : Finset ℕ) (q : ℕ) : Prop :=
  ∀ p ∈ S, ¬ p ∣ q+1

def shell (S : Finset ℕ) (A : ℕ) : Finset ℕ :=
  S.filter fun q => A < q ∧ q ≤ 2*A

noncomputable def terminalsBelow (S : Finset ℕ) (U : ℕ) : Finset ℕ := by
  classical
  exact S.filter fun q => q ≤ U ∧ Terminal S q

theorem mem_terminalsBelow {S : Finset ℕ} {U q : ℕ} :
    q ∈ terminalsBelow S U ↔ q∈S ∧ q≤U ∧ Terminal S q := by
  classical
  exact mem_filter

theorem parent_growth {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    {r q : ℕ} (h : Parent S r q) : 2*(r-1) ≤ q-1 := by
  obtain ⟨hr,hq,hd⟩ := h
  have hrOdd := Nat.odd_iff.mp ((hS r hr).1.odd_of_ne_two (hS r hr).2)
  have hqOdd := Nat.odd_iff.mp ((hS q hq).1.odd_of_ne_two (hS q hq).2)
  obtain ⟨m,hm⟩ := hd
  have hMod := congrArg (fun z : ℕ => z%2) hm
  rw [Nat.mul_mod,hrOdd,one_mul,Nat.mod_mod] at hMod
  have hmPos : 0 < m := by
    by_contra h
    have hmZero : m=0 := by omega
    rw [hmZero,mul_zero] at hm
    omega
  have hmMin : 2 ≤ m := by omega
  have hProduct := Nat.mul_le_mul_left r hmMin
  rw [←hm] at hProduct
  omega

private theorem parent_strict {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    {r q : ℕ} (h : Parent S r q) : r < q := by
  have hg := parent_growth hS h
  have hPrime := (hS r h.1).1.two_le
  omega

private theorem path_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    {u v : ℕ} (h : ReflTransGen (Parent S) u v) : u ≤ v := by
  induction h with
  | refl => exact le_rfl
  | tail hPrev hEdge ih => exact ih.trans (parent_strict hS hEdge).le

private theorem path_growth {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    {u v : ℕ} (h : ReflTransGen (Parent S) u v) : u=v ∨ 2*(u-1) ≤ v-1 := by
  cases h with
  | refl => exact Or.inl rfl
  | tail hPrev hEdge =>
    have hLe := path_le hS hPrev
    have hG := parent_growth hS hEdge
    exact Or.inr (by omega)

private theorem descendant_terminal {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    {q : ℕ} (hq : q∈S) :
    ∃ l : ℕ, l∈S ∧ Terminal S l ∧ ReflTransGen (Parent S) l q := by
  classical
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hTerminal : Terminal S q
    · exact ⟨q,hq,hTerminal,.refl⟩
    · change ¬ (∀ p ∈ S, ¬p ∣ q+1) at hTerminal
      push Not at hTerminal
      obtain ⟨r,hr,hDiv⟩ := hTerminal
      have hEdge : Parent S r q := ⟨hr,hq,hDiv⟩
      obtain ⟨l,hl,hTerm,hPath⟩ := ih r (parent_strict hS hEdge) hr
      exact ⟨l,hl,hTerm,hPath.tail hEdge⟩

private theorem same_shell {S : Finset ℕ} {A q r l : ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (hUnique : Relator.RightUnique (Parent S))
    (hq : q∈shell S A) (hr : r∈shell S A)
    (hQ : ReflTransGen (Parent S) l q) (hR : ReflTransGen (Parent S) l r) : q=r := by
  obtain ⟨_,hqA,hqU⟩ := mem_filter.mp hq
  obtain ⟨_,hrA,hrU⟩ := mem_filter.mp hr
  rcases ReflTransGen.total_of_right_unique hUnique hQ hR with h | h
  · rcases path_growth hS h with hSame | hDist
    · exact hSame
    · omega
  · rcases path_growth hS h with hSame | hDist
    · exact hSame.symm
    · omega

/-- Each vertex in (A,2A] can be assigned a different terminal at most 2A. -/
theorem shell_card_le_terminals {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hUnique : Relator.RightUnique (Parent S)) (A : ℕ) :
    (shell S A).card ≤ (terminalsBelow S (2*A)).card := by
  classical
  let leaf (q : ℕ) := if hq : q∈S then Classical.choose (descendant_terminal hS hq) else q
  have hLeaf (q : ℕ) (hq : q∈S) :
      leaf q∈S ∧ Terminal S (leaf q) ∧ ReflTransGen (Parent S) (leaf q) q := by
    unfold leaf
    rw [dif_pos hq]
    exact Classical.choose_spec (descendant_terminal hS hq)
  apply card_le_card_of_injOn leaf
  · intro q hq
    obtain ⟨hqS,_,hqBound⟩ := mem_filter.mp hq
    obtain ⟨hl,hTerm,hPath⟩ := hLeaf q hqS
    exact mem_terminalsBelow.mpr ⟨hl,(path_le hS hPath).trans hqBound,hTerm⟩
  · intro q hq r hr he
    have hqPath := (hLeaf q (mem_filter.mp hq).1).2.2
    have hrPath := (hLeaf r (mem_filter.mp hr).1).2.2
    rw [←he] at hrPath
    exact same_shell hS hUnique hq hr hqPath hrPath

private theorem different_branches {S : Finset ℕ} {p r q : ℕ}
    (hS : ∀ z ∈ S, z.Prime ∧ z ≠ 2) (hUnique : Relator.RightUnique (Parent S))
    (hp : Parent S p q) (hr : Parent S r q) (hNe : p≠r) :
    ¬ ReflTransGen (Parent S) p r := by
  intro hPath
  rcases hPath.cases_head with hEq | ⟨x,hPx,hXr⟩
  · exact hNe hEq
  · have hEq := hUnique hPx hp
    exact (not_le_of_gt (parent_strict hS hr)) (hEq ▸ path_le hS hXr)

private theorem two_descendants {S : Finset ℕ} {p r q B : ℕ}
    (hS : ∀ z ∈ S, z.Prime ∧ z ≠ 2) (hUnique : Relator.RightUnique (Parent S))
    (hp : Parent S p q) (hr : Parent S r q) (hNe : p≠r) (hpB : p≤B) (hrB : r≤B) :
    ∃ pair : ℕ×ℕ, pair.1 ∈ terminalsBelow S B ∧ pair.2 ∈ terminalsBelow S B ∧
      pair.1 ≠ pair.2 ∧ ReflTransGen (Parent S) pair.1 q ∧ ReflTransGen (Parent S) pair.2 q := by
  obtain ⟨l,hl,hLt,hLp⟩ := descendant_terminal hS hp.1
  obtain ⟨m,hm,hMt,hMr⟩ := descendant_terminal hS hr.1
  refine ⟨(l,m),mem_terminalsBelow.mpr ⟨hl,(path_le hS hLp).trans hpB,hLt⟩,
    mem_terminalsBelow.mpr ⟨hm,(path_le hS hMr).trans hrB,hMt⟩,?_,hLp.tail hp,hMr.tail hr⟩
  change l≠m
  intro hEq
  subst m
  rcases ReflTransGen.total_of_right_unique hUnique hLp hMr with hPr | hRp
  · exact different_branches hS hUnique hp hr hNe hPr
  · exact different_branches hS hUnique hr hp hNe.symm hRp

/-- Each two-branch vertex uses two different terminals, and a shell
cannot reuse either terminal for a different vertex. -/
theorem two_branch_shell_card {S T : Finset ℕ} {A B : ℕ} (hT : T ⊆ shell S A)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (hUnique : Relator.RightUnique (Parent S))
    (hTwo : ∀ q ∈ T, ∃ p r : ℕ, p≠r ∧ Parent S p q ∧ Parent S r q ∧ p≤B ∧ r≤B) :
    2*T.card ≤ (terminalsBelow S B).card := by
  classical
  have hData (q : ℕ) (hq : q∈T) :
      ∃ pair : ℕ×ℕ, pair.1 ∈ terminalsBelow S B ∧ pair.2 ∈ terminalsBelow S B ∧
        pair.1 ≠ pair.2 ∧ ReflTransGen (Parent S) pair.1 q ∧ ReflTransGen (Parent S) pair.2 q := by
    obtain ⟨p,r,hNe,hP,hR,hPB,hRB⟩ := hTwo q hq
    exact two_descendants hS hUnique hP hR hNe hPB hRB
  let pair (q : ℕ) := if hq : q∈T then Classical.choose (hData q hq) else (q,q)
  have hPair (q : ℕ) (hq : q∈T) :
      (pair q).1 ∈ terminalsBelow S B ∧ (pair q).2 ∈ terminalsBelow S B ∧
        (pair q).1≠(pair q).2 ∧ ReflTransGen (Parent S) (pair q).1 q ∧
        ReflTransGen (Parent S) (pair q).2 q := by
    unfold pair
    rw [dif_pos hq]
    exact Classical.choose_spec (hData q hq)
  let pick (q : ℕ×Bool) := if q.2 then (pair q.1).1 else (pair q.1).2
  have hPick (q : ℕ) (b : Bool) (hq : q∈T) :
      pick (q,b)∈terminalsBelow S B ∧ ReflTransGen (Parent S) (pick (q,b)) q := by
    obtain ⟨hL,hR,_,hLp,hRp⟩ := hPair q hq
    cases b
    · exact ⟨hR,hRp⟩
    · exact ⟨hL,hLp⟩
  have hCard : (T ×ˢ (univ : Finset Bool)).card ≤ (terminalsBelow S B).card := by
    apply card_le_card_of_injOn pick
    · intro x hx
      exact (hPick x.1 x.2 (mem_product.mp hx).1).1
    · rintro ⟨q,b⟩ hq ⟨r,d⟩ hr he
      have hqT := (mem_product.mp hq).1
      have hrT := (mem_product.mp hr).1
      have hQP := (hPick q b hqT).2
      have hRP := (hPick r d hrT).2
      rw [←he] at hRP
      have hEq := same_shell hS hUnique (hT hqT) (hT hrT) hQP hRP
      change q=r at hEq
      subst r
      have hNe := (hPair q hqT).2.2.1
      cases b <;> cases d
      · rfl
      · exact (hNe (Eq.symm he)).elim
      · exact (hNe he).elim
      · rfl
  simpa only [card_product,card_univ,Fintype.card_bool,Nat.mul_comm] using hCard

#print axioms Erdos1052FixedCoreLeaves.shell_card_le_terminals
#print axioms Erdos1052FixedCoreLeaves.two_branch_shell_card

end Erdos1052FixedCoreLeaves
