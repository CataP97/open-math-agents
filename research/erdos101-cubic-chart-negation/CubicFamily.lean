import CubicPolynomial

/-! An unbounded family of regular, nonvertical cubic triples. -/

namespace Erdos101CubicChart

open EuclideanGeometry MvPolynomial Finset

noncomputable def chartPoints (m : ℕ) : Finset ℝ² :=
  (range (5*m+1)).image (fun u : ℕ => cubicPoint ((u:ℝ)-3*(m:ℝ)))

theorem chart_points_card_le (m : ℕ) (hm : 0 < m) : (chartPoints m).card ≤ 6*m := by
  have hCard : (chartPoints m).card ≤ (range (5*m+1)).card := card_image_le
  rw [card_range] at hCard
  omega

theorem chart_points_on_curve (m : ℕ) :
    ∀ p ∈ chartPoints m, eval (fun i => p i) cubicPolynomial=0 := by
  intro p hp
  obtain ⟨u,_,rfl⟩ := mem_image.mp hp
  exact cubic_point_on_chart _

private theorem nonnegative_point_in_chart {m u : ℕ} (hu : u ≤ 2*m) :
    cubicPoint (u:ℝ) ∈ chartPoints m := by
  refine mem_image.mpr ⟨3*m+u,mem_range.mpr (by omega),?_⟩
  apply congrArg cubicPoint
  push_cast
  ring

private theorem negative_point_in_chart {m u : ℕ} (hu : u ≤ 3*m) :
    cubicPoint (-(u:ℝ)) ∈ chartPoints m := by
  refine mem_image.mpr ⟨3*m-u,mem_range.mpr (by omega),?_⟩
  apply congrArg cubicPoint
  rw [Nat.cast_sub hu]
  push_cast
  ring

abbrev ChartTriple (m : ℕ) := ↥(chartPoints m) × ↥(chartPoints m) × ↥(chartPoints m)

private def leftIndex {m : ℕ} (ij : Fin m × Fin m) : ℕ := ij.1.val+1
private def rightIndex {m : ℕ} (ij : Fin m × Fin m) : ℕ := m+ij.2.val+1

private theorem left_index_le {m : ℕ} (ij : Fin m × Fin m) : leftIndex ij ≤ m := by
  have := ij.1.isLt
  dsimp [leftIndex]
  omega

private theorem right_index_le {m : ℕ} (ij : Fin m × Fin m) : rightIndex ij ≤ 2*m := by
  have := ij.2.isLt
  dsimp [rightIndex]
  omega

private theorem index_order {m : ℕ} (ij : Fin m × Fin m) :
    0 < (leftIndex ij:ℝ) ∧ (leftIndex ij:ℝ) < (rightIndex ij:ℝ) := by
  have hPos : 0 < leftIndex ij := by simp [leftIndex]
  have hLt : m < rightIndex ij := by dsimp [rightIndex]; omega
  exact ⟨by exact_mod_cast hPos, by exact_mod_cast ((left_index_le ij).trans_lt hLt)⟩

noncomputable def graphTriple (m : ℕ) (ij : Fin m × Fin m) : ChartTriple m :=
  ⟨⟨cubicPoint (leftIndex ij:ℝ),nonnegative_point_in_chart (by
      have := left_index_le ij
      omega)⟩,
    ⟨cubicPoint (rightIndex ij:ℝ),nonnegative_point_in_chart (right_index_le ij)⟩,
    ⟨cubicPoint (-((leftIndex ij:ℝ)+(rightIndex ij:ℝ))),by
      simpa only [Nat.cast_add] using (negative_point_in_chart (m := m) (u := leftIndex ij+rightIndex ij)
        (by have := left_index_le ij; have := right_index_le ij; omega))⟩⟩

private theorem indices_determine_pair {m : ℕ} {ij kl : Fin m × Fin m}
    (hLeft : (leftIndex ij:ℝ)=(leftIndex kl:ℝ))
    (hRight : (rightIndex ij:ℝ)=(rightIndex kl:ℝ)) : ij=kl := by
  have hLN : leftIndex ij=leftIndex kl := by exact_mod_cast hLeft
  have hRN : rightIndex ij=rightIndex kl := by exact_mod_cast hRight
  apply Prod.ext
  · apply Fin.ext
    dsimp [leftIndex] at hLN
    omega
  · apply Fin.ext
    dsimp [rightIndex] at hRN
    omega

private theorem graphTriple_inj (m : ℕ) : Function.Injective (graphTriple m) := by
  intro ij kl h
  apply indices_determine_pair
  · exact congrArg (fun t : ChartTriple m => (t.1 : ℝ²) 0) h
  · exact congrArg (fun t : ChartTriple m => (t.2.1 : ℝ²) 0) h

noncomputable def chartTriples (m : ℕ) : Finset (ChartTriple m) := by
  classical
  exact univ.image (graphTriple m)

private theorem chart_triple_index {m : ℕ} {t : ChartTriple m} (ht : t ∈ chartTriples m) :
    ∃ ij : Fin m × Fin m, graphTriple m ij=t := by
  classical
  obtain ⟨ij,_,he⟩ := mem_image.mp (show t ∈ (univ : Finset (Fin m × Fin m)).image (graphTriple m) from ht)
  exact ⟨ij,he⟩

theorem chart_triples_card (m : ℕ) : (chartTriples m).card=m^2 := by
  classical
  rw [chartTriples,card_image_of_injective _ (graphTriple_inj m),
    card_univ,Fintype.card_prod,Fintype.card_fin,pow_two]

theorem chart_triples_on_distinct_lines (m : ℕ) :
    ((chartTriples m : Finset (ChartTriple m)) : Set (ChartTriple m)).InjOn
      (fun t => line[ℝ,(t.1 : ℝ²),(t.2.1 : ℝ²)]) := by
  intro t ht u hu hLine
  obtain ⟨ij,rfl⟩ := chart_triple_index ht
  obtain ⟨kl,rfl⟩ := chart_triple_index hu
  obtain ⟨hLeft,hOrder⟩ := index_order ij
  obtain ⟨hOtherLeft,hOtherOrder⟩ := index_order kl
  have hParams := cubic_positive_secants_injective hLeft hOrder hOtherLeft hOtherOrder hLine
  exact congrArg (graphTriple m) (indices_determine_pair hParams.1 hParams.2)

theorem chart_triples_regular (m : ℕ) :
    ∀ t ∈ chartTriples m,
      (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
      (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
      Collinear ℝ ({(t.1 : ℝ²),(t.2.1 : ℝ²),(t.2.2 : ℝ²)} : Set ℝ²) ∧
      eval (fun i => (t.1 : ℝ²) i) (pderiv 1 cubicPolynomial) ≠ 0 ∧
      eval (fun i => (t.2.1 : ℝ²) i) (pderiv 1 cubicPolynomial) ≠ 0 ∧
      eval (fun i => (t.2.2 : ℝ²) i) (pderiv 1 cubicPolynomial) ≠ 0 := by
  intro t ht
  obtain ⟨ij,rfl⟩ := chart_triple_index ht
  obtain ⟨hLeft,hOrder⟩ := index_order ij
  have h1 : (leftIndex ij : ℝ) ≠ -((leftIndex ij : ℝ) + (rightIndex ij : ℝ)) := by linarith
  have h2 : (rightIndex ij : ℝ) ≠ -((leftIndex ij : ℝ) + (rightIndex ij : ℝ)) := by linarith
  exact ⟨hOrder.ne,h1,h2,cubic_triple_collinear hOrder.ne,
    cubic_y_derivative_eval _,cubic_y_derivative_eval _,cubic_y_derivative_eval _⟩

theorem chart_triples_density (m : ℕ) :
    (1/36 : ℝ)*((6*m : ℕ):ℝ)^2 ≤ (chartTriples m).card := by
  rw [chart_triples_card]
  push_cast
  ring_nf
  exact le_rfl

#print axioms chart_triples_card
#print axioms chart_triples_on_distinct_lines
#print axioms chart_triples_regular
#print axioms chart_triples_density

end Erdos101CubicChart
