import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! The two-adic residue at a Fermat root constrains its simple suppliers. -/

namespace Erdos1052FermatSuffix

open Relation

def Pure (u v : ℕ) : Prop := ∃ e : ℕ, v+1=2^e*u

def PureEdge (u v : ℕ) : Prop := Odd u ∧ 2*u ≤ v+1 ∧ Pure u v

theorem pure_step_backwards {k u v : ℕ} (hk : 0 < k) (uo : Odd u)
    (vp : 1 ≤ v) (edge : Pure u v) (divisor : 2^(k+1) ∣ v-1) :
    v+1=2*u ∧ 2^k ∣ u-1 := by
  obtain ⟨e,he⟩ := edge
  obtain ⟨t,ht⟩ := divisor
  rw [pow_succ,show 2^k*2=2*2^k by ring,mul_assoc] at ht
  have hsum : v+1=2*(2^k*t)+2 := by omega
  have edPos : e≠0 := by
    intro ez
    rw [ez,pow_zero,one_mul] at he
    have u2 := Nat.odd_iff.mp uo
    omega
  have no4 : ¬4∣v+1 := by
    obtain ⟨j,hj⟩ := (show 2 ∣ 2^k from pow_dvd_pow 2 (by omega : 1≤k))
    have scaled : 2^k*t=2*(j*t) := by rw [hj,mul_assoc]
    omega
  have edSmall : e≤1 := by
    by_contra! high
    have four : (4:ℕ)∣2^e := pow_dvd_pow 2 (by omega : 2≤e)
    exact no4 (he ▸ four.mul_right u)
  have ed1 : e=1 := by omega
  rw [ed1,pow_one] at he
  exact ⟨he,⟨t,by omega⟩⟩

theorem pure_walk_monotone {p q : ℕ} (hp : 1≤p) (walk : ReflTransGen PureEdge p q) :
    p≤q := by
  induction walk with
  | refl => exact le_rfl
  | tail _ ed ih =>
    have := ed.2.1
    omega

/-- A suffix consisting of a specified number of doubling-minus-one edges. -/
inductive Doubling (start : ℕ) : ℕ → ℕ → Prop
  | nil : Doubling start 0 start
  | push {k u v : ℕ} : Doubling start k u → v+1=2*u → Doubling start (k+1) v

theorem pure_path_suffix {p : ℕ} (hp : 1≤p) (no4 : ¬4∣p-1) :
    ∀ k {q : ℕ}, ReflTransGen PureEdge p q → 2^(k+1) ∣ q-1 →
      ∃ u, ReflTransGen PureEdge p u ∧ Doubling u k q ∧ q-1 = 2^k*(u-1) := by
  intro k
  induction k with
  | zero =>
    intro q walk _
    exact ⟨q,walk,.nil,by simp⟩
  | succ k ih =>
    intro q walk dv
    cases walk with
    | refl =>
      exact (no4 ((show (4:ℕ) ∣ 2^(k+1+1) from pow_dvd_pow 2 (by omega : 2≤k+1+1)).trans dv)).elim
    | @tail w q walkTo ed =>
      have qpos := hp.trans (pure_walk_monotone hp (walkTo.tail ed))
      obtain ⟨edge,rest⟩ := pure_step_backwards (k:=k+1) (by omega) ed.1 qpos ed.2.2 dv
      obtain ⟨u,pref,suffix,eq⟩ := ih walkTo rest
      refine ⟨u,pref,suffix.push edge,?_⟩
      have wpos := hp.trans (pure_walk_monotone hp walkTo)
      calc
        q-1 = 2*(w-1) := by omega
        _ = 2*(2^k*(u-1)) := by rw [eq]
        _ = 2^(k+1)*(u-1) := by rw [pow_succ]; ring

theorem pure_path_fermat_bound {p q k : ℕ} (hp : 1≤p) (no4 : ¬4∣p-1)
    (walk : ReflTransGen PureEdge p q) (divisor : 2^(k+1)∣q-1) :
    2^k*(p-1)+1≤q := by
  obtain ⟨u,pref,_,eq⟩ := pure_path_suffix hp no4 k walk divisor
  have h := Nat.mul_le_mul_left (2^k) (Nat.sub_le_sub_right (pure_walk_monotone hp pref) 1)
  have qpos := hp.trans (pure_walk_monotone hp walk)
  exact (Nat.succ_le_succ (h.trans_eq eq.symm)).trans_eq (Nat.sub_add_cancel qpos)

theorem first_pure_four {z p : ℕ} (zpos : 0<z) (pBig : 4*z-1≤p)
    (ed : Pure z p) : 4 ∣ p+1 ∧ ¬4∣p-1 := by
  obtain ⟨e,he⟩ := ed
  have e2 : 2≤e := by
    by_contra! small
    have options : e=0 ∨ e=1 := by omega
    rcases options with rfl|rfl <;> simp at he <;> omega
  have h : 4 ∣ p+1 := he ▸ (show (4:ℕ) ∣ 2^e from pow_dvd_pow 2 e2).mul_right z
  exact ⟨h,by omega⟩

theorem split_walk {E : ℕ → ℕ → Prop} {p q : ℕ} (walk : ReflTransGen E p q)
    (odd : ∀ {u v}, E u v → Odd u) (grow : ∀ {u v}, E u v → 2*u≤v+1) :
    ReflTransGen PureEdge p q ∨
      ∃ u v, ReflTransGen E p u ∧ E u v ∧ ¬Pure u v ∧ ReflTransGen E v q := by
  classical
  induction walk with
  | refl => exact Or.inl .refl
  | @tail u v prev edge ih =>
    rcases ih with pure|⟨a,b,left,link,mixed,right⟩
    · by_cases here : Pure u v
      · exact Or.inl (pure.tail ⟨odd edge,grow edge,here⟩)
      · exact Or.inr ⟨u,v,prev,edge,here,.refl⟩
    · exact Or.inr ⟨a,b,left,link,mixed,right.tail edge⟩

theorem mixed_odd_factor {u v : ℕ} (dvd : u∣v+1) (mixed : ¬Pure u v) :
    ∃ d : ℕ, d.Prime ∧ d≠2 ∧ u*d∣v+1 := by
  classical
  obtain ⟨m,hm⟩ := dvd
  have m0 : m≠0 := by intro zero; simp [zero] at hm
  by_contra! none
  have unique {d : ℕ} (dp : d.Prime) (dm : d∣m) : d=2 := by
    by_contra d2
    exact none d dp d2 (hm ▸ Nat.mul_dvd_mul_left u dm)
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd m0 @unique
  refine mixed ⟨m.primeFactorsList.length,hm.trans ?_⟩
  exact (congrArg (u*·) hpow).trans (Nat.mul_comm _ _)

theorem marked_pure_chain {a z p q : ℕ} (form : ordCompl[2] a=1)
    (zBig : 2*a+1≤z) (pBig : 4*z-1≤p) (first : Pure z p)
    (walk : ReflTransGen PureEdge p q) (last : 4*a∣q-1) :
    16*a^2+4*a+1≤q := by
  have eq := Nat.ordProj_mul_ordCompl_eq_self a 2
  rw [form,mul_one] at eq
  let k := a.factorization 2
  have ha : a=2^k := eq.symm
  have a2 : 2*a=2^(k+1) := by rw [ha,pow_succ,mul_comm]
  have a4 : 4*a=2^((k+1)+1) := by rw [ha,pow_succ,pow_succ]; ring
  have hp : 1≤p := by omega
  have dp : 2^((k+1)+1)∣q-1 := a4 ▸ last
  have larger := pure_path_fermat_bound hp (first_pure_four (by omega) pBig first).2 walk dp
  rw [←a2] at larger
  have pLower : 8*a+2≤p-1 := by omega
  calc
    16*a^2+4*a+1 = (2*a)*(8*a+2)+1 := by ring
    _ ≤ (2*a)*(p-1)+1 := Nat.succ_le_succ (Nat.mul_le_mul_left _ pLower)
    _ ≤ q := larger

end Erdos1052FermatSuffix

#print axioms Erdos1052FermatSuffix.pure_step_backwards
#print axioms Erdos1052FermatSuffix.pure_path_suffix
#print axioms Erdos1052FermatSuffix.split_walk
#print axioms Erdos1052FermatSuffix.mixed_odd_factor
#print axioms Erdos1052FermatSuffix.marked_pure_chain
