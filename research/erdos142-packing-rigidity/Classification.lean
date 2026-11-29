import FullGapRigidity
import AdjacentOmissions

/-! Classification at the consecutive-block packing bound for odd lengths at least five. -/

namespace Erdos142FinitePacking

private theorem offsets {t k : ℕ} (kp : 1 < k) (f : Fin (t+1) → ℕ)
    (bounds : ∀ i, 1 ≤ f i ∧ f i ≤ k)
    (adj : ∀ i : Fin t, f i.castSucc = f i.succ ∨ f i.castSucc = k ∧ f i.succ = 1) :
    (∃ c, 1 ≤ c ∧ c ≤ k ∧ ∀ i, f i=c) ∨
      ∃ s, 0<s ∧ s ≤ t ∧ ∀ i, f i = if i.val<s then k else 1 := by
  have anti : Antitone f := Fin.antitone_iff_succ_le.mpr fun i => by
    rcases adj i with h | ⟨h,g⟩ <;> omega
  by_cases even : ∀ i : Fin t, f i.castSucc = f i.succ
  · have mono : Monotone f := Fin.monotone_iff_le_succ.mpr fun i => (even i).le
    let first : Fin (t+1) := ⟨0,by omega⟩
    exact Or.inl ⟨f first,(bounds first).1,(bounds first).2,fun i => by
      have fi : first ≤ i := Nat.zero_le _
      exact le_antisymm (anti fi) (mono fi)⟩
  · push Not at even
    obtain ⟨j,ne⟩ := even
    obtain ⟨top,bot⟩ := (adj j).resolve_left ne
    refine Or.inr ⟨j.val+1,by omega,by omega,fun i => ?_⟩
    split_ifs with before
    · have le : i ≤ j.castSucc := by change i.val ≤ j.val; omega
      exact le_antisymm (bounds i).2 (top ▸ anti le)
    · have le : j.succ ≤ i := by change j.val+1 ≤ i.val; omega
      exact le_antisymm (bot ▸ anti le) (bounds i).1

private theorem row_of {k t x : ℕ} (kp : 0<k) (xl : 1 ≤ x) (xu : x ≤ t*k) :
    ∃ i : Fin t, i.val*k+1 ≤ x ∧ x ≤ (i.val+1)*k := by
  have it : (x-1)/k<t := (Nat.div_lt_iff_lt_mul kp).mpr (by omega)
  have lo := Nat.div_mul_le_self (x-1) k
  have rem := Nat.mod_lt (x-1) kp
  have div := Nat.mod_add_div (x-1) k
  rw [Nat.mul_comm k] at div
  refine ⟨⟨(x-1)/k,it⟩,?_ ,?_⟩
  · change (x-1)/k*k+1 ≤ x
    omega
  · change x ≤ ((x-1)/k+1)*k
    rw [Nat.add_mul,one_mul]
    omega

/-- Equality forces a single residue class of omissions in the first k-1 rows. -/
theorem odd_length_rigidity {u : ℕ} {A : Finset ℕ}
    (free : (A : Set ℕ).IsAPOfLengthFree ((2*u+5 : ℕ) : ℕ∞))
    (total : ((Finset.Icc 1 ((2*u+5)*(2*u+4))) \ A).card=2*u+4) :
    ∃ c < 2*u+5, ∀ x ∈ Finset.Icc 1 ((2*u+5)*(2*u+4)), x∉A ↔ x%(2*u+5)=c := by
  classical
  let k := 2*u+5
  let t := 2*u+3
  have k2 : 2 ≤ k := by dsimp [k]; omega
  have ksub : k-1=t+1 := rfl
  change (A : Set ℕ).IsAPOfLengthFree (k : ℕ∞) at free
  change ((Finset.Icc 1 (k*(t+1))) \ A).card=t+1 at total
  rw [Nat.mul_comm k] at total
  change ∃ c < k, ∀ x ∈ Finset.Icc 1 (k*(t+1)), x∉A ↔ x%k=c
  rw [Nat.mul_comm k]
  let H (i : Fin (t+1)) := Finset.Icc (i.val*k+1) ((i.val+1)*k) \ A
  have size (i : Fin (t+1)) : (H i).card=1 :=
    aligned_holes k2 (by omega) free total
  have nonempty (i : Fin (t+1)) : ∃ x, x∈H i :=
    Finset.card_pos.mp (by rw [size]; decide)
  choose hole hh using nonempty
  have unique (i : Fin (t+1)) (x : ℕ) (hx : x∈H i) : x=hole i := by
    obtain ⟨a,eq⟩ := Finset.card_eq_one.mp (size i)
    have hi := hh i
    rw [eq] at hx hi
    exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hi).symm
  have specs (i : Fin (t+1)) : i.val*k+1 ≤ hole i ∧ hole i ≤ (i.val+1)*k ∧ hole i∉A := by
    obtain ⟨⟨l,h⟩,a⟩ := (Finset.mem_sdiff.mp (hh i)).imp Finset.mem_Icc.mp id
    exact ⟨l,h,a⟩
  let off (i : Fin (t+1)) := hole i-i.val*k
  have offspec (i : Fin (t+1)) : 1 ≤ off i ∧ off i ≤ k ∧ hole i=i.val*k+off i := by
    obtain ⟨l,h,_⟩ := specs i
    rw [Nat.add_mul,one_mul] at h
    dsimp [off]
    omega
  have adj (i : Fin t) :
      off i.castSucc=off i.succ ∨ off i.castSucc=k ∧ off i.succ=1 := by
    obtain ⟨ol,ou,oe⟩ := offspec i.castSucc
    obtain ⟨nl,nu,ne⟩ := offspec i.succ
    have sep := adjacent_gap k2 ksub.le (j:=i.val) (by omega) free total
      (hh i.castSucc) (hh i.succ)
    change hole i.castSucc=i.val*k+off i.castSucc at oe
    change hole i.succ=(i.val+1)*k+off i.succ at ne
    rw [Nat.add_mul,one_mul] at ne
    rcases sep with h | h
    · right; omega
    · left; omega
  have modHole (i : Fin (t+1)) : (hole i)%k = (off i)%k := by
    rw [(offspec i).2.2,Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod]
  rcases offsets (by omega : 1<k) off (fun i => ⟨(offspec i).1,(offspec i).2.1⟩) adj
    with ⟨c,_,_,common⟩ | ⟨s,sp,st,switch⟩
  · refine ⟨c%k,Nat.mod_lt _ (by omega),fun x hx => ?_⟩
    obtain ⟨l,h⟩ := Finset.mem_Icc.mp hx
    obtain ⟨i,il,iu⟩ := row_of (by omega : 0<k) l h
    constructor
    · intro absent
      have equal := unique i x (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨il,iu⟩,absent⟩)
      rw [equal,modHole,common]
    · intro residue
      have hMod : x%k=(hole i)%k := by rw [modHole,common,residue]
      have inside := specs i
      have same {a b : ℕ} (al : i.val*k+1 ≤ a) (bu : b ≤ (i.val+1)*k)
          (ab : a ≤ b) (mod : a%k=b%k) : a=b := by
        have close : b-a<k := by rw [Nat.add_mul,one_mul] at bu; omega
        have dvd := (Nat.modEq_iff_dvd' ab).mp mod
        have zero := Nat.eq_zero_of_dvd_of_lt dvd close
        omega
      have equal : x=hole i := by
        rcases le_total x (hole i) with xy|yx
        · exact same il inside.2.1 xy hMod
        · exact (same inside.1 iu yx hMod.symm).symm
      exact equal ▸ inside.2.2
  · exfalso
    have shape (x : ℕ) (l : 1 ≤ x) (h : x ≤ (t+1)*k) (absent : x∉A) :
        (x%k=0 ∧ x ≤ s*k) ∨ (x%k=1 ∧ s*k<x) := by
      obtain ⟨i,il,iu⟩ := row_of (by omega : 0<k) l h
      have eq := unique i x (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨il,iu⟩,absent⟩)
      rw [eq,modHole,switch]
      split_ifs with lt
      · exact Or.inl ⟨Nat.mod_self _,(specs i).2.1.trans (Nat.mul_le_mul_right k (by omega))⟩
      · have ge := Nat.mul_le_mul_right k (show s ≤ i.val by omega)
        exact Or.inr ⟨Nat.mod_eq_of_lt (by omega),by have := (specs i).1; omega⟩
    obtain ⟨a,a1,last,avoids⟩ := Erdos142ResiduePacking.switch_progression (u:=u) sp st
    change a+(k-1)*t ≤ k*(k-1) at last
    rw [ksub,Nat.mul_comm k] at last
    change ∀ i < k, ¬ (((a+i*t)%k = 0 ∧ a+i*t ≤ s*k) ∨
      ((a+i*t)%k = 1 ∧ s*k < a+i*t)) at avoids
    have term (i : ℕ) (hi : i<k) : a+i*t∈A := by
      by_contra no
      have il := Nat.mul_le_mul_right t (show i ≤ t+1 by omega)
      exact avoids i hi (shape _ (by omega) (by omega) no)
    have hP := Erdos142ResiduePacking.indexed_progression a t k (by dsimp [t]; omega)
    have bad : (k : ℕ∞) ≤ 1 := free _ (by
      intro x hx
      obtain ⟨i,hi,eq⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
      change a+i*t=x at eq
      rw [← eq]
      exact term i (Finset.mem_range.mp hi)) hP
    have : k ≤ 1 := by exact_mod_cast bad
    omega

end Erdos142FinitePacking

#print axioms Erdos142FinitePacking.odd_length_rigidity
