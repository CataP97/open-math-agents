import LineSpan

/-! Count close pairs and vertical columns in a finite lattice strip. -/

namespace Erdos101Parabolic

open Finset

def xFiber (S : Finset (ℤ×ℤ)) (x : ℤ) : Finset (ℤ×ℤ) := S.filter (fun p => p.1=x)

def neighbors (S : Finset (ℤ×ℤ)) (W : ℕ) (p : ℤ×ℤ) : Finset (ℤ×ℤ) :=
  (range W).biUnion (fun j => xFiber S (p.1+(j:ℤ)+1))

private theorem mem_neighbors {S : Finset (ℤ×ℤ)} {p q : ℤ×ℤ} {W : ℕ}
    (hq : q∈S) (different : p.1 < q.1) (gap : q.1-p.1 ≤ (W:ℤ)) :
    q∈neighbors S W p := by
  let j := (q.1-p.1-1).toNat
  have cast : (j:ℤ)=q.1-p.1-1 := Int.toNat_of_nonneg (by omega)
  refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr ?_,mem_filter.mpr ⟨hq,?_⟩⟩
  · omega
  · omega

theorem column_bound {S : Finset (ℤ×ℤ)} {a : ℤ} {D : ℕ} (strip : InStrip S a D) (x : ℤ) :
    (xFiber S x).card ≤ D+1 := by
  have count : (Icc a (a+(D:ℤ))).card = D+1 := by rw [Int.card_Icc]; omega
  refine (card_le_card_of_injOn pointHeight ?_ ?_).trans count.le
  · intro p hp
    exact mem_Icc.mpr (strip p (mem_filter.mp hp).1)
  · intro p hp q hq eq
    have xs : p.1=q.1 := ((mem_filter.mp hp).2).trans ((mem_filter.mp hq).2).symm
    apply Prod.ext xs
    unfold pointHeight at eq
    rw [xs] at eq
    omega

theorem nonvertical_count_of_close_pair {S : Finset (ℤ×ℤ)} {W M : ℕ}
    (maxColumn : ∀ x, (xFiber S x).card ≤ M) (F : Finset (ℝ×ℝ))
    (certificates : ∀ L∈F, ∃ p q, p∈onLine S L ∧ q∈onLine S L ∧
      p.1 < q.1 ∧ q.1-p.1 ≤ (W:ℤ)) :
    F.card ≤ S.card*W*M := by
  classical
  choose! p q chosen using certificates
  let close := S.sigma (neighbors S W)
  let toPair : ℝ×ℝ → Σ _ : ℤ×ℤ, ℤ×ℤ := fun L => ⟨p L,q L⟩
  have into : Set.MapsTo toPair (F:Set (ℝ×ℝ)) (close:Set (Σ _ : ℤ×ℤ, ℤ×ℤ)) := by
    intro L hL
    obtain ⟨hp,hq,lt,gap⟩ := chosen L hL
    exact mem_sigma.mpr ⟨(mem_onLine.mp hp).1,mem_neighbors (mem_onLine.mp hq).1 lt gap⟩
  have inj : Set.InjOn toPair (F:Set (ℝ×ℝ)) := by
    intro L hl K hk eq
    obtain ⟨hp,hq,lt,_⟩ := chosen L hl
    obtain ⟨hp',hq',_,_⟩ := chosen K hk
    have left : p L=p K := congrArg Sigma.fst eq
    have right : q L=q K := congrArg (fun x : Σ _ : ℤ×ℤ, ℤ×ℤ => x.2) eq
    rw [←left] at hp'
    rw [←right] at hq'
    exact distinct_abscissae_determine_coefficients lt (mem_onLine.mp hp).2
      (mem_onLine.mp hq).2 (mem_onLine.mp hp').2 (mem_onLine.mp hq').2
  have bound (p : ℤ×ℤ) : (neighbors S W p).card ≤ W*M := by
    unfold neighbors
    simpa using card_biUnion_le_card_mul (range W)
      (fun j => xFiber S (p.1+(j:ℤ)+1)) M (fun j _ => maxColumn _)
  calc
    F.card ≤ close.card := card_le_card_of_injOn toPair into inj
    _ = ∑ p∈S, (neighbors S W p).card := card_sigma _ _
    _ ≤ ∑ _p∈S, (W*M) := sum_le_sum (fun p _ => bound p)
    _ = _ := by simp [Nat.mul_assoc]

theorem nonvertical_strip_count {S : Finset (ℤ×ℤ)} {a : ℤ} {D M : ℕ}
    (strip : InStrip S a D) (maxColumn : ∀ x, (xFiber S x).card ≤ M)
    (F : Finset (ℝ×ℝ)) (rich : ∀ L∈F, 3 ≤ (onLine S L).card) :
    F.card ≤ S.card*(D+1)*M := by
  apply nonvertical_count_of_close_pair maxColumn F
  simpa only [Nat.cast_add, Nat.cast_one] using fun L hL => line_span_pair strip (rich L hL)

def verticalColumns (S : Finset (ℤ×ℤ)) (k : ℕ) : Finset ℤ :=
  (S.image Prod.fst).filter (fun x => k ≤ (xFiber S x).card)

theorem vertical_count (S : Finset (ℤ×ℤ)) (k : ℕ) :
    k*(verticalColumns S k).card ≤ S.card := by
  have h := card_eq_sum_card_image (fun p : ℤ×ℤ => p.1) S
  calc
    _ = ∑ _x∈verticalColumns S k, k := by simp [Nat.mul_comm]
    _ ≤ ∑ x∈verticalColumns S k, (xFiber S x).card :=
      sum_le_sum fun x hx => (mem_filter.mp hx).2
    _ ≤ ∑ x∈S.image Prod.fst, (xFiber S x).card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := h.symm

theorem four_line_strip_count {S : Finset (ℤ×ℤ)} {a : ℤ} {D : ℕ}
    (strip : InStrip S a D) (F : Finset (ℝ×ℝ)) (rich : ∀ L∈F, 4 ≤ (onLine S L).card) :
    F.card+(verticalColumns S 4).card ≤ S.card*(D+1)^2+S.card/4 := by
  have h := nonvertical_strip_count strip (column_bound strip) F (fun L hL => by
    exact (by decide : 3 ≤ 4).trans (rich L hL))
  have v : (verticalColumns S 4).card ≤ S.card/4 := by
    have hv := vertical_count S 4
    omega
  simpa only [pow_two, Nat.mul_assoc] using Nat.add_le_add h v

end Erdos101Parabolic

#print axioms Erdos101Parabolic.column_bound
#print axioms Erdos101Parabolic.nonvertical_count_of_close_pair
#print axioms Erdos101Parabolic.nonvertical_strip_count
#print axioms Erdos101Parabolic.vertical_count
#print axioms Erdos101Parabolic.four_line_strip_count
