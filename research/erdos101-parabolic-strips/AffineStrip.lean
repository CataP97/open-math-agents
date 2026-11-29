import EuclideanLines
import ShortPair

/-! Transfer the lattice bound to the exact four-point lines counted in #101. -/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos101Parabolic

open Finset

noncomputable def carrier (S : Finset (ℤ × ℤ)) : Set ℝ² :=
  (S.map planeEmbedding : Finset ℝ²)

private theorem mem_carrier {S : Finset (ℤ × ℤ)} {r : ℝ²} :
    r ∈ carrier S ↔ ∃ p ∈ S, planePoint p = r :=
  mem_map

theorem carrier_ncard (S : Finset (ℤ × ℤ)) : (carrier S).ncard = S.card := by
  simp [carrier]

theorem finite_carrier (S : Finset (ℤ × ℤ)) : (carrier S).Finite :=
  (S.map planeEmbedding).finite_toSet

private theorem marked_card (S : Finset (ℤ × ℤ)) (L : AffineSubspace ℝ ℝ²)
    [DecidablePred fun p : ℤ × ℤ => planePoint p ∈ L] :
    (S.filter (fun p => planePoint p ∈ L)).card = ((↑L : Set ℝ²) ∩ carrier S).ncard := by
  let marked := S.filter (fun p => planePoint p ∈ L)
  have eq : (↑L : Set ℝ²) ∩ carrier S = carrier marked := by
    ext r
    change (r ∈ L ∧ r ∈ carrier S) ↔ r ∈ carrier marked
    simp only [mem_carrier]
    constructor
    · rintro ⟨hr, p, hp, rfl⟩
      exact ⟨p, mem_filter.mpr ⟨hp, hr⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(mem_filter.mp hp).2, p, (mem_filter.mp hp).1, rfl⟩
  rw [eq, carrier_ncard]

private theorem spanning_pair {S : Finset (ℤ × ℤ)} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (carrier S)) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ affineSpan ℝ {planePoint p, planePoint q} = L := by
  obtain ⟨⟨u, hu, v, hv, different, rfl⟩, _⟩ := h
  obtain ⟨p, hp, rfl⟩ := mem_carrier.mp hu
  obtain ⟨q, hq, rfl⟩ := mem_carrier.mp hv
  exact ⟨p, hp, q, hq, fun e => different (congrArg planePoint e), rfl⟩

private theorem finite_lines (S : Finset (ℤ × ℤ)) :
    (linesWithPointsFor 4 (carrier S)).Finite := by
  classical
  let line (v : (ℤ × ℤ) × (ℤ × ℤ)) :=
    affineSpan ℝ {planePoint v.1, planePoint v.2}
  refine ((S ×ˢ S).image line).finite_toSet.subset ?_
  intro L hL
  obtain ⟨p, hp, q, hq, _, eq⟩ := spanning_pair hL
  exact mem_image.mpr ⟨(p,q), mem_product.mpr ⟨hp,hq⟩, eq⟩

private theorem line_labels {α : Type*} (U : Finset (AffineSubspace ℝ ℝ²))
    (line : α → AffineSubspace ℝ ℝ²) [Nonempty α]
    (forms : ∀ L ∈ U, ∃ c, L = line c) :
    ∃ C : Finset α, C.card = U.card ∧ (∀ c ∈ C, line c ∈ U) := by
  classical
  choose! c hc using forms
  have inj : Set.InjOn c (U : Set (AffineSubspace ℝ ℝ²)) := by
    intro L hL K hK eq
    rw [hc L hL, hc K hK, eq]
  refine ⟨U.image c, card_image_of_injOn inj, ?_⟩
  intro x hx
  obtain ⟨L, hL, rfl⟩ := mem_image.mp hx
  rwa [← hc L hL]

private theorem graph_count {S : Finset (ℤ × ℤ)} {c : ℝ × ℝ}
    (h : graphLine c ∈ linesWithPointsFor 4 (carrier S)) :
    (onLine S c).card = 4 := by
  classical
  have sz := (show _ ∧ ((↑(graphLine c) : Set ℝ²) ∩ carrier S).ncard = 4 from h).2
  rw [← marked_card] at sz
  simpa [onLine, mem_graphLine, planePoint] using sz

private theorem vertical_in_columns {S : Finset (ℤ × ℤ)} {x : ℤ}
    (h : verticalLine x ∈ linesWithPointsFor 4 (carrier S)) :
    x ∈ verticalColumns S 4 := by
  classical
  have sz := (show _ ∧ ((↑(verticalLine x) : Set ℝ²) ∩ carrier S).ncard = 4 from h).2
  rw [← marked_card] at sz
  have size : (xFiber S x).card = 4 := by
    simpa [xFiber, mem_verticalLine, planePoint] using sz
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (xFiber S x).card by omega)
  obtain ⟨hpS, hpx⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_image.mpr ⟨p,hpS,hpx⟩, size.ge⟩

theorem affine_four_line_count_with_column_cap {S : Finset (ℤ × ℤ)} {a : ℤ} {D M : ℕ}
    (strip : InStrip S a D) (maxColumn : ∀ x, (xFiber S x).card ≤ M) :
    (linesWithPointsFor 4 (carrier S)).ncard ≤ S.card * Nat.sqrt (D/2) * M + S.card/4 := by
  classical
  let finite := finite_lines S
  let all := finite.toFinset
  let isVertical (L : AffineSubspace ℝ ℝ²) := ∃ x, L = verticalLine x
  let V := all.filter isVertical
  let G := all.filter (fun L => ¬ isVertical L)
  have registered {L : AffineSubspace ℝ ℝ²} (h : L ∈ all) :
      L ∈ linesWithPointsFor 4 (carrier S) := finite.mem_toFinset.mp h
  obtain ⟨columns, nColumns, columnMaps⟩ :=
    line_labels V verticalLine (fun _ h => (mem_filter.mp h).2)
  obtain ⟨graphs, nGraphs, graphMaps⟩ := line_labels G graphLine (by
    intro L hL
    obtain ⟨known, nV⟩ := mem_filter.mp hL
    obtain ⟨p, _, q, _, different, eq⟩ := spanning_pair (registered known)
    rw [← eq] at nV ⊢
    exact (lattice_line_shape different).resolve_left nV)
  have graphBound : graphs.card ≤ S.card * Nat.sqrt (D/2) * M :=
    four_nonvertical_short_count strip maxColumn graphs (fun c hc =>
      (graph_count (registered (mem_filter.mp (graphMaps c hc)).1)).ge)
  have columnSub : columns ⊆ verticalColumns S 4 := fun x hx =>
    vertical_in_columns (registered (mem_filter.mp (columnMaps x hx)).1)
  have verticalBound : columns.card ≤ S.card/4 := by
    have hv := vertical_count S 4
    have hs := card_le_card columnSub
    omega
  have total : V.card + G.card = all.card := card_filter_add_card_filter_not isVertical
  rw [Set.ncard_eq_toFinset_card _ finite, ← show V.card + G.card = finite.toFinset.card from total,
    ← nColumns, ← nGraphs, Nat.add_comm columns.card]
  exact Nat.add_le_add graphBound verticalBound

theorem affine_four_line_strip_count {S : Finset (ℤ × ℤ)} {a : ℤ} {D : ℕ}
    (strip : InStrip S a D) :
    (linesWithPointsFor 4 (carrier S)).ncard ≤ S.card * Nat.sqrt (D/2) * (D+1) + S.card/4 :=
  affine_four_line_count_with_column_cap strip (column_bound strip)

end Erdos101Parabolic

#print axioms Erdos101Parabolic.carrier_ncard
#print axioms Erdos101Parabolic.finite_carrier
#print axioms Erdos101Parabolic.affine_four_line_count_with_column_cap
#print axioms Erdos101Parabolic.affine_four_line_strip_count
