import TernaryRoots
import DescentSupport

/-! The two seed families have a single injective set of off-seed successors. -/

namespace Erdos1052Ternary764

open Finset Erdos1052Binary764

def binaryRoots (n : ℕ) : Finset ℕ :=
  (2^n.factorization 2+1).primeFactors

def allRoots (n : ℕ) : Finset ℕ := binaryRoots n ∪ ternaryRoots

private theorem binary_root {n q : ℕ} (pos : 0 < n.factorization 2)
    (even : Even (n.factorization 2)) (hq : q ∈ binaryRoots n) :
    q.Prime ∧ 3<q ∧ q ∣ 2^n.factorization 2+1 := by
  obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp hq
  have q2 : q ≠ 2 := by
    rintro rfl
    exact Nat.prime_two.not_dvd_one
      ((Nat.dvd_add_iff_right (dvd_pow_self 2 pos.ne')).mpr div)
  have q3 : q ≠ 3 := by
    rintro rfl
    exact (Erdos1052RepeatedValuation.no_even_supply Nat.prime_three
      (by decide) (by decide : ¬3 ∣ 2) even) div
  exact ⟨prime,by have := prime.two_le; omega,div⟩

private theorem binary_root_supply {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pos : 0 < n.factorization 2) (hq : q ∈ binaryRoots n) : Supply n 2 q := by
  have div := (Nat.mem_primeFactors.mp hq).2.1
  exact binary_supply hn pos (Nat.mod_eq_of_lt (by omega)) div

private theorem ternary_root_supply {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (e3 : n.factorization 3=764) (hq : q ∈ ternaryRoots) : Supply n 3 q :=
  three_supply hn e3 (root_prime hq).2.2

theorem roots_disjoint {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (only : RepeatedThree n)
    (e3 : n.factorization 3=764) (pos : 0 < n.factorization 2) :
    Disjoint (binaryRoots n) ternaryRoots := by
  refine Finset.disjoint_left.mpr fun q hb ht => ?_
  obtain ⟨prime,big,_⟩ := root_prime ht
  exact two_supply_conflict hn only prime big (by decide : 2 ≠ 3)
    (binary_root_supply hn pos hb) (ternary_root_supply hn e3 ht)

private theorem joint_root {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (e3 : n.factorization 3=764) (pos : 0 < n.factorization 2)
    (even : Even (n.factorization 2)) (hq : q ∈ allRoots n) :
    q.Prime ∧ 3<q ∧ ∃ s : ℕ, (s=2 ∨ s=3) ∧ Supply n s q := by
  rcases Finset.mem_union.mp hq with hb|ht
  · obtain ⟨p,large,_⟩ := binary_root pos even hb
    exact ⟨p,large,2,Or.inl rfl,binary_root_supply hn pos hb⟩
  · obtain ⟨p,large,_⟩ := root_prime ht
    exact ⟨p,large,3,Or.inr rfl,ternary_root_supply hn e3 ht⟩

structure OffSeedSuccessor (n q r : ℕ) : Prop where
  prime : r.Prime
  large : 3<r
  divides : r ∣ q+1
  member : r ∈ n.primeFactors
  simple : n.factorization r=1
  outside : r ∉ allRoots n

theorem joint_successors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (only : RepeatedThree n)
    (e3 : n.factorization 3=764) (pos : 0 < n.factorization 2)
    (even : Even (n.factorization 2))
    (binary : ∀ q ∈ binaryRoots n, ∃ r : ℕ, r.Prime ∧ 3<r ∧ r ∣ q+1) :
    ∃ f : {q // q ∈ allRoots n} → ℕ,
      Function.Injective f ∧ ∀ q, OffSeedSuccessor n q.val (f q) := by
  classical
  have qinfo (q : {q // q ∈ allRoots n}) := joint_root hn e3 pos even q.property
  have qsupply (q : {q // q ∈ allRoots n}) : ∃ r : ℕ,
      r.Prime ∧ 3<r ∧ r ∣ q.val+1 ∧ Supply n q.val r := by
    obtain ⟨p,large,s,_,sq⟩ := qinfo q
    have available : ∃ r : ℕ, r.Prime ∧ 3<r ∧ r ∣ q.val+1 := by
      rcases Finset.mem_union.mp q.property with hb | ht
      · exact binary q.val hb
      · have mem := mem_of_supply hn p large sq
        have simple : Erdos1052Descent.Simple n q.val :=
          ⟨mem,by omega,simple_exp hn only mem large⟩
        have bound := Erdos1052Descent.successor_valuation_le hn simple Nat.prime_three (by decide)
        rw [e3] at bound
        exact ternary_has_successor ht bound
    obtain ⟨r,rp,rl,rd⟩ := available
    exact ⟨r,rp,rl,rd,successor_supply hn only p large sq rd⟩
  choose f prime large divides supplies using qsupply
  refine ⟨f,?_,?_⟩
  · intro a b eq
    apply Subtype.ext
    by_contra! different
    have bdual : Supply n b.val (f a) := by rw [eq]; exact supplies b
    exact two_supply_conflict hn only (prime a) (large a) different (supplies a) bdual
  · intro q
    have mem := mem_of_supply hn (prime q) (large q) (supplies q)
    refine ⟨prime q,large q,divides q,mem,simple_exp hn only mem (large q),?_⟩
    intro inside
    obtain ⟨_,_,s,small,source⟩ := joint_root hn e3 pos even inside
    have different : q.val ≠ s := by
      have largeQ := (qinfo q).2.1
      rcases small with rfl|rfl <;> omega
    exact two_supply_conflict hn only (prime q) (large q) different (supplies q) source

/-- Both seed families and their successors are disjoint in the odd support. -/
theorem odd_support_of_joint_successors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (only : RepeatedThree n) (e3 : n.factorization 3=764) (pos : 0 < n.factorization 2)
    (even : Even (n.factorization 2))
    (binary : ∀ q ∈ binaryRoots n, ∃ r : ℕ, r.Prime ∧ 3<r ∧ r ∣ q+1) :
    2*((binaryRoots n).card+ternaryRoots.card)+1 ≤
      (n.primeFactors.filter (fun p => p ≠ 2)).card := by
  classical
  obtain ⟨f,inj,properties⟩ := joint_successors hn only e3 pos even binary
  let R := allRoots n
  let M := R.attach.image f
  let O := n.primeFactors.filter (fun p => p ≠ 2)
  have mcard : M.card = R.card := by rw [Finset.card_image_of_injective _ inj,Finset.card_attach]
  have d : Disjoint R M := Finset.disjoint_left.mpr fun r hr hm => by
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hm
    exact (properties q).outside hr
  have rthree : 3 ∉ R := fun hr => by
    have large := (joint_root hn e3 pos even hr).2.1
    omega
  have mthree : 3 ∉ M := fun hm => by
    obtain ⟨q,_,h⟩ := Finset.mem_image.mp hm
    exact (properties q).large.ne h.symm
  have bigThree : 3 ∈ n.primeFactors := (root_41 hn e3).1
  have sub : insert 3 (R ∪ M) ⊆ O := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl|h
    · exact Finset.mem_filter.mpr ⟨bigThree,by decide⟩
    rcases Finset.mem_union.mp h with hr|hm
    · obtain ⟨prime,big,s,_,source⟩ := joint_root hn e3 pos even hr
      exact Finset.mem_filter.mpr ⟨mem_of_supply hn prime big source,by omega⟩
    · obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hm
      have big := (properties q).large
      exact Finset.mem_filter.mpr ⟨(properties q).member,by omega⟩
  have card := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem (by simp [rthree,mthree]),Finset.card_union_of_disjoint d,mcard] at card
  have rc : R.card = (binaryRoots n).card+ternaryRoots.card :=
    Finset.card_union_of_disjoint (roots_disjoint hn only e3 pos)
  rw [rc] at card
  change _ ≤ O.card
  omega

theorem binary_budget_of_joint_successors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (only : RepeatedThree n) (e3 : n.factorization 3=764) (pos : 0 < n.factorization 2)
    (even : Even (n.factorization 2))
    (binary : ∀ q ∈ binaryRoots n, ∃ r : ℕ, r.Prime ∧ 3<r ∧ r ∣ q+1) :
    2*((binaryRoots n).card+ternaryRoots.card) ≤ n.factorization 2 := by
  have lo := odd_support_of_joint_successors hn only e3 pos even binary
  have cap := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
  rw [← Nat.factorization_def _ Nat.prime_two] at cap
  have := lo.trans cap
  omega

end Erdos1052Ternary764

#print axioms Erdos1052Ternary764.roots_disjoint
#print axioms Erdos1052Ternary764.joint_successors
#print axioms Erdos1052Ternary764.binary_budget_of_joint_successors
#print axioms Erdos1052Ternary764.odd_support_of_joint_successors
