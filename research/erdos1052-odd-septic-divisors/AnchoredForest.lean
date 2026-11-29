import ForestFoundations

/-! Abundance bounds with specified initial paths in the prime-supply forest. -/

namespace SepticNine

open Finset

def abundance (p : ℕ) : ℚ := ((p : ℚ)+1)/p

def leafWeight (p : ℕ) : ℚ := ((p : ℚ)+1)/(p-1)

abbrev ternary (P : Finset ℕ) : ℕ := ∑ p ∈ P, (p+1).factorization 3

abbrev Ledger (P : Finset ℕ) : Prop :=
  ∀ r, 3 < r → (∑ p ∈ P, (p+1).factorization r) ≤ if r ∈ P then 1 else 0

lemma abundance_nonneg (p : ℕ) : 0 ≤ abundance p := by
  unfold abundance
  positivity

private lemma leaf_nonneg {p : ℕ} (hp : 3 < p) : 0 ≤ leafWeight p := by
  have h : (3 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by linarith) (by linarith)

/-- The remaining leaves are paid for by one unused anchor, by the Mersenne
tail, or by a unit of the ternary budget. -/
theorem anchored_product {P A : Finset ℕ} {b : ℕ} (w : ℕ → ℚ)
    (pr : ∀ p ∈ P, p.Prime ∧ 3<p) (ledger : Ledger P)
    (cost : ternary P ≤ b) (sub : A ⊆ P)
    (cover : ∀ p ∈ P, p ∈ ({5,7,11,17,23,31,127} : Finset ℕ) → p ∈ A)
    (w1 : ∀ q ∈ A, 1 ≤ w q)
    (supplier : ∀ q ∈ A, ∀ p ∈ P \ A, q ∣ p+1 → leafWeight p ≤ w q) :
    (∏ p ∈ P, abundance p) ≤
      (∏ p ∈ A, abundance p*w p)*(2048/2047)*(24/23)^(b-ternary A) := by
  classical
  let T := P \ A
  let L := T.filter (fun p => ∀ r ∈ T, ¬r ∣ p+1)
  let N := L.filter (fun p => ∃ a ∈ A, a ∣ p+1)
  let R := L \ N
  let C := R.filter (fun p => 3 ∣ p+1)
  let M := R \ C
  have ts : T ⊆ P := sdiff_subset
  have ls : L ⊆ T := filter_subset _ _
  have ns : N ⊆ L := filter_subset _ _
  have rs : R ⊆ L := sdiff_subset
  have cs : C ⊆ R := filter_subset _ _
  have ms : M ⊆ R := sdiff_subset
  have absSmall {p a : ℕ} (pt : p ∈ T) (aSmall : a ∈ ({5,7,11,17,23,31,127} : Finset ℕ)) :
      p ≠ a := fun e => (mem_sdiff.mp pt).2 (cover p (ts pt) (e.symm ▸ aSmall))
  have unique {r : ℕ} (hr : r ∈ P) :=
    (label_facts ledger (pr r hr).1 (pr r hr).2).2
  have tp : (∏ p ∈ T, abundance p) ≤ ∏ p ∈ L, leafWeight p :=
    graham_leaf_bound T (fun p hp => pr p (ts hp))
      (fun r hr p hp q hq => unique (ts hr) p (ts hp) q (ts hq))
  have choice : ∀ p : ℕ, ∃ a, p ∈ N → a ∈ A ∧ a ∣ p+1 := by
    intro p
    by_cases h : p ∈ N
    · obtain ⟨a, ha, hd⟩ := (mem_filter.mp h).2
      exact ⟨a, fun _ => ⟨ha, hd⟩⟩
    · exact ⟨0, fun g => (h g).elim⟩
  choose f hf using choice
  have image_sub : N.image f ⊆ A := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    exact (hf p hp).1
  have inj : Set.InjOn f (N : Set ℕ) := by
    intro p hp q hq same
    exact unique (sub (hf p hp).1) p (ts (ls (ns hp))) q (ts (ls (ns hq)))
      (hf p hp).2 (same ▸ (hf q hq).2)
  have nle : (∏ p ∈ N, leafWeight p) ≤ ∏ a ∈ A, w a := calc
    _ ≤ ∏ p ∈ N, w (f p) := prod_le_prod
      (fun p hp => leaf_nonneg (pr p (ts (ls (ns hp)))).2)
      (fun p hp => supplier _ (hf p hp).1 p (ls (ns hp)) (hf p hp).2)
    _ = ∏ a ∈ N.image f, w a := (prod_image (fun _ ha _ hb same => inj ha hb same)).symm
    _ ≤ ∏ a ∈ A, w a := prod_le_prod_of_subset_of_one_le image_sub
      (fun a ha => zero_le_one.trans (w1 a (image_sub ha))) (fun a ha _ => w1 a ha)
  have noLarge {p : ℕ} (hp : p ∈ R) (q : ℕ) (qp : q.Prime) (q3 : 3 < q) :
      ¬q ∣ p+1 := by
    intro dv
    obtain ⟨lp, np⟩ := mem_sdiff.mp hp
    obtain ⟨pt, nt⟩ := mem_filter.mp lp
    have qP := (label_facts ledger qp q3).1 p (ts pt) dv
    by_cases qA : q ∈ A
    · exact np (mem_filter.mpr ⟨lp, q, qA, dv⟩)
    · exact nt q (mem_sdiff.mpr ⟨qP, qA⟩) dv
  have mle : (∏ p ∈ M, leafWeight p) ≤ (2048/2047 : ℚ) := by
    have spec (p : ℕ) (hp : p ∈ M) : 8191 ≤ p ∧ ∃ k : ℕ, p+1 = 2^k := by
      obtain ⟨rp, cp⟩ := mem_sdiff.mp hp
      have pt := ls (rs rp)
      have no3 : ¬3 ∣ p+1 := fun h => cp (mem_filter.mpr ⟨rp, h⟩)
      have power := two_pow_of_only_two (n := p+1) (by omega) fun q qp q2 dv => by
        by_cases q3 : q=3
        · exact no3 (q3 ▸ dv)
        · exact noLarge rp q qp (by have := qp.two_le; omega) dv
      exact ⟨mersenne_ge_8191 (pr p (ts pt)).1 (pr p (ts pt)).2
        (absSmall pt (by decide)) (absSmall pt (by decide)) (absSmall pt (by decide)) power, power⟩
    have h := mersenne_tail_aux M.card M 8191 rfl (by decide) spec
    exact h.trans (by norm_num)
  have cmin (p : ℕ) (hp : p ∈ C) : 47 ≤ p := by
    obtain ⟨rp, d3⟩ := mem_filter.mp hp
    have pt := ls (rs rp)
    exact l3_ge_47 (pr p (ts pt)).1 (pr p (ts pt)).2
      (absSmall pt (by decide)) (absSmall pt (by decide)) (absSmall pt (by decide))
      (absSmall pt (by decide)) d3 (noLarge rp)
  have cT : C ⊆ T := cs.trans (rs.trans ls)
  have ccard : C.card ≤ b-ternary A := by
    have dis : Disjoint C A := disjoint_left.mpr fun p hp => (mem_sdiff.mp (cT hp)).2
    have union := (sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p+1).factorization 3)
      (union_subset (cT.trans ts) sub) (fun _ _ _ => Nat.zero_le _)).trans cost
    rw [sum_union dis] at union
    have unit : C.card ≤ ∑ p ∈ C, (p+1).factorization 3 := calc
      _ = ∑ _p ∈ C, 1 := by simp
      _ ≤ _ := sum_le_sum fun p hp =>
        Nat.prime_three.factorization_pos_of_dvd (by omega) (mem_filter.mp hp).2
    change _ + ternary A ≤ b at union
    omega
  have cle : (∏ p ∈ C, leafWeight p) ≤ (24/23 : ℚ)^(b-ternary A) := calc
    _ ≤ ∏ _p ∈ C, (24/23 : ℚ) := prod_le_prod
      (fun p hp => leaf_nonneg (pr p (ts (cT hp))).2)
      (fun p hp => (B_anti (by decide) (cmin p hp)).trans (by norm_num))
    _ = (24/23 : ℚ)^C.card := prod_const _
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) ccard
  have lsplit : (∏ p ∈ L, leafWeight p) =
      (∏ p ∈ N, leafWeight p)*(∏ p ∈ M, leafWeight p)*(∏ p ∈ C, leafWeight p) := by
    rw [←prod_sdiff ns (f := leafWeight), ←prod_sdiff cs (f := leafWeight)]
    ring
  have apos : 0 ≤ ∏ p ∈ A, abundance p := prod_nonneg fun p _ => abundance_nonneg p
  have wpos : 0 ≤ ∏ p ∈ A, w p := prod_nonneg fun p hp => zero_le_one.trans (w1 p hp)
  have mpos : 0 ≤ ∏ p ∈ M, leafWeight p :=
    prod_nonneg fun p hp => leaf_nonneg (pr p (ts (ls (rs (ms hp))))).2
  have cpos : 0 ≤ ∏ p ∈ C, leafWeight p :=
    prod_nonneg fun p hp => leaf_nonneg (pr p (ts (cT hp))).2
  calc
    (∏ p ∈ P, abundance p) = (∏ p ∈ T, abundance p)*(∏ p ∈ A, abundance p) :=
      (prod_sdiff sub).symm
    _ ≤ (∏ p ∈ L, leafWeight p)*(∏ p ∈ A, abundance p) := mul_le_mul_of_nonneg_right tp apos
    _ ≤ ((∏ p ∈ A, w p)*(2048/2047)*(24/23)^(b-ternary A))*(∏ p ∈ A, abundance p) := by
      rw [lsplit]
      refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul nle mle mpos wpos) cle cpos ?_) apos
      positivity
    _ = _ := by rw [prod_mul_distrib]; ring

end SepticNine

#print axioms SepticNine.anchored_product
