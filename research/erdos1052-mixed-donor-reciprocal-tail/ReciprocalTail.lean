import Mathlib

/-! A uniform reciprocal tail from an injective prime child and fixed-multiplier sieves. -/

namespace Erdos1052ReciprocalTail

open Finset

noncomputable def primePairWeight (m r : ℕ) : ℝ :=
  if r.Prime ∧ (m*r-1).Prime then 1/(r:ℝ) else 0

private theorem pair_weight_nonneg (m r : ℕ) : 0 ≤ primePairWeight m r := by
  unfold primePairWeight
  split <;> positivity

private theorem sum_charge {T : Finset ℕ} {c : ℕ → ℕ} (hc : Set.InjOn c T)
    {f g : ℕ → ℝ} (hle : ∀ p∈T, f p ≤ g (c p)) :
    (∑ p∈T, f p) ≤ ∑ r∈T.image c, g r := by
  rw [sum_image hc]
  exact sum_le_sum hle

/-- A bounded child reciprocal sum and fixed-multiplier pair convergence give
one cutoff that works for every finite configuration. -/
theorem uniform_reciprocal_tail
    (sieve : ∀ m : ℕ, 2 ≤ m → Summable (primePairWeight m)) {ε : ℝ} (hε : 0<ε) :
    ∃ B : ℕ, ∀ (S T : Finset ℕ) (c : ℕ → ℕ),
      (∀ r∈S, r.Prime) →
      (∀ p∈T, p.Prime ∧ c p∈S ∧ c p∣p+1 ∧ 2*c p ≤ p+1) →
      Set.InjOn c T → (∑ r∈S, (1:ℝ)/r) ≤ 1 →
      (∑ p∈T.filter (fun p => B ≤ p), (1:ℝ)/p) < ε := by
  classical
  obtain ⟨D, hD⟩ := exists_nat_gt (max (2:ℝ) (2/ε))
  have hD2 : (2:ℝ) < D := (le_max_left _ _).trans_lt hD
  have hD0 : 0 < (D:ℝ) := by linarith
  have hDpos : 0 < D := by exact_mod_cast hD0
  have hDiv : (1:ℝ)/D < ε/2 := by
    apply (div_lt_iff₀ hD0).mpr
    have h := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hD)
    nlinarith
  let g (r : ℕ) := ∑ m∈Icc 2 D, primePairWeight m r
  have gNonneg (r : ℕ) : 0 ≤ g r := sum_nonneg (fun m _ => pair_weight_nonneg m r)
  have gSummable : Summable g := by
    have finiteSummable (F : Finset ℕ) (hF : ∀ m∈F, 2 ≤ m) :
        Summable (fun r => ∑ m∈F, primePairWeight m r) := by
      induction F using Finset.induction_on with
      | empty => simp
      | @insert m F hn ih =>
        simp only [sum_insert hn]
        exact (sieve m (hF m (mem_insert_self _ _))).add
          (ih (fun a ha => hF a (mem_insert_of_mem ha)))
    exact finiteSummable _ (fun m hm => (mem_Icc.mp hm).1)
  obtain ⟨K, hK⟩ := summable_iff_vanishing_norm.mp gSummable (ε/2) (by positivity)
  let R := K.sup id + 1
  refine ⟨D*R, ?_⟩
  intro S T c hS hT hInj hBudget
  let U := T.filter (fun p => D*R ≤ p)
  let m (p : ℕ) := (p+1)/c p
  let L := U.filter (fun p => D < m p)
  let F := U.filter (fun p => ¬ D < m p)
  have base (p : ℕ) (hp : p∈U) :
      p.Prime ∧ (c p).Prime ∧ c p∈S ∧ m p*c p=p+1 ∧ 2 ≤ m p := by
    obtain ⟨hpP, hc, hdiv, ht⟩ := hT p (mem_filter.mp hp).1
    have hcp := hS _ hc
    have hq : m p*c p=p+1 := Nat.div_mul_cancel hdiv
    have hm : 2 ≤ m p := Nat.le_of_mul_le_mul_right (hq.symm ▸ ht) hcp.pos
    exact ⟨hpP,hcp,hc,hq,hm⟩
  have hLsub : L.image c ⊆ S := by
    intro r hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    exact (base p (mem_filter.mp hp).1).2.2.1
  have hLbound : (∑ p∈L, (1:ℝ)/p) ≤ (1:ℝ)/D := by
    calc
      _ ≤ ∑ r∈L.image c, ((1:ℝ)/D)*((1:ℝ)/r) := by
        apply sum_charge
        · intro a ha b hb h
          exact hInj (mem_filter.mp (mem_filter.mp ha).1).1
            (mem_filter.mp (mem_filter.mp hb).1).1 h
        · intro p hp
          obtain ⟨_, hc, _, hq, _⟩ := base p (mem_filter.mp hp).1
          have hm : D+1 ≤ m p := (mem_filter.mp hp).2
          have hmul := Nat.mul_le_mul_right (c p) hm
          rw [Nat.add_mul, one_mul, hq] at hmul
          have hdc : D*c p ≤ p := by have := hc.two_le; omega
          have hpos : (0:ℝ) < (D:ℝ)*(c p:ℝ) := by exact_mod_cast Nat.mul_pos hDpos hc.pos
          calc
            (1:ℝ)/p ≤ (1:ℝ)/((D:ℝ)*(c p:ℝ)) :=
              one_div_le_one_div_of_le hpos (by exact_mod_cast hdc)
            _ = (1/(D:ℝ))*(1/(c p:ℝ)) := by rw [one_div_mul_one_div]
      _ = ((1:ℝ)/D)*(∑ r∈L.image c, (1:ℝ)/r) := by rw [mul_sum]
      _ ≤ (1:ℝ)/D := by
        have hb : (∑ r∈L.image c, (1:ℝ)/r) ≤ 1 :=
          (sum_le_sum_of_subset_of_nonneg hLsub (fun _ _ _ => by positivity)).trans hBudget
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (1:ℝ)/D)
  have hFdisj : Disjoint (F.image c) K := by
    rw [disjoint_left]
    intro r hr hrK
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    obtain ⟨hpU, hM⟩ := mem_filter.mp hp
    obtain ⟨_, _, _, hq, _⟩ := base p hpU
    have hsup : c p ≤ K.sup id := le_sup (f:=id) hrK
    have hle : p+1 ≤ D*(K.sup id) := by
      rw [← hq]
      exact Nat.mul_le_mul (Nat.le_of_not_gt hM) hsup
    have hCut := (mem_filter.mp hpU).2
    dsimp [R] at hCut
    rw [Nat.mul_add, mul_one] at hCut
    omega
  have hFbound : (∑ p∈F, (1:ℝ)/p) < ε/2 := by
    have hsmall := hK (F.image c) hFdisj
    rw [Real.norm_eq_abs, abs_of_nonneg (sum_nonneg (fun r _ => gNonneg r))] at hsmall
    apply lt_of_le_of_lt _ hsmall
    apply sum_charge
    · intro a ha b hb h
      exact hInj (mem_filter.mp (mem_filter.mp ha).1).1
        (mem_filter.mp (mem_filter.mp hb).1).1 h
    · intro p hp
      obtain ⟨hpU,hM⟩ := mem_filter.mp hp
      obtain ⟨hpP,hcp,_,hq,hm⟩ := base p hpU
      have hmr : m p∈Icc 2 D := mem_Icc.mpr ⟨hm,Nat.le_of_not_gt hM⟩
      have hline : (m p*c p-1).Prime := by rw [hq, Nat.add_sub_cancel]; exact hpP
      have hpr : c p ≤ p := by
        have hh := (hT p (mem_filter.mp hpU).1).2.2.2
        have := hcp.two_le
        omega
      calc
        (1:ℝ)/p ≤ (1:ℝ)/(c p) :=
          one_div_le_one_div_of_le (by exact_mod_cast hcp.pos) (by exact_mod_cast hpr)
        _ = primePairWeight (m p) (c p) := by simp [primePairWeight,hcp,hline]
        _ ≤ g (c p) :=
          single_le_sum (f:=fun a => primePairWeight a (c p)) (fun a _ => pair_weight_nonneg _ _) hmr
  have hsplit : (∑ p∈L,(1:ℝ)/p)+(∑ p∈F,(1:ℝ)/p) = ∑ p∈U,(1:ℝ)/p :=
    sum_filter_add_sum_filter_not U (fun p => D < m p) _
  change (∑ p∈U,(1:ℝ)/p) < ε
  rw [← hsplit]
  linarith

#print axioms uniform_reciprocal_tail

end Erdos1052ReciprocalTail
