import ConvexGap
import RealLineCharts

/-! Select a short pair of actual marks on each nonvertical rich line. -/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos101CurvedStrip

open Finset
open Erdos101Parabolic (graphLine mem_graphLine)

def FitsStrip (S : Finset ℝ²) (I : Set ℝ) (f : ℝ → ℝ) (lower D : ℝ) : Prop :=
  ∀ p∈S, p 0∈I ∧ lower ≤ p 1-f (p 0) ∧ p 1-f (p 0) ≤ lower+D

noncomputable def onAffine (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) : Finset ℝ² := by
  classical
  exact S.filter (fun p => p∈L)

theorem mem_onAffine {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {p : ℝ²} :
    p∈onAffine S L ↔ p∈S ∧ p∈L := by
  classical
  exact Finset.mem_filter

theorem onAffine_ncard (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    (onAffine S L).card = ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard := by
  have eq : (onAffine S L : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext p
    change p∈onAffine S L ↔ p∈L ∧ p∈S
    exact mem_onAffine.trans and_comm
  rw [← eq, Set.ncard_coe_finset]

theorem graph_close_pair {S : Finset ℝ²} {I : Set ℝ} {f : ℝ → ℝ} {lower κ D : ℝ}
    (strip : FitsStrip S I f lower D) (shape : ConvexOn ℝ I (fun t => f t-κ*t^2))
    (curvature : 0 < κ) (width : 0 ≤ D) (c : ℝ×ℝ)
    (rich : 4 ≤ (onAffine S (graphLine c)).card) :
    ∃ p q, p∈onAffine S (graphLine c) ∧ q∈onAffine S (graphLine c) ∧
      p 0 < q 0 ∧ q 0-p 0 ≤ radius κ D := by
  classical
  let on := onAffine S (graphLine c)
  let X := on.image (fun p : ℝ² => p 0)
  have inj : Set.InjOn (fun p : ℝ² => p 0) (on : Set ℝ²) :=
    (graph_abscissa_injective c).mono (fun _ h => (mem_onAffine.mp h).2)
  have large : 4 ≤ X.card := by
    dsimp [X]
    rwa [card_image_of_injOn inj]
  let index (i : Fin 4) : Fin X.card := ⟨i.val, i.isLt.trans_le large⟩
  let x (i : Fin 4) := X.orderEmbOfFin rfl (index i)
  have samples (i : Fin 4) : ∃ p, p∈on ∧ p 0=x i :=
    mem_image.mp (X.orderEmbOfFin_mem rfl (index i))
  choose p selected using samples
  have inc : StrictMono (fun i => p i 0) := by
    intro i j ij
    change p i 0 < p j 0
    rw [(selected i).2,(selected j).2]
    exact (X.orderEmbOfFin rfl).strictMono (show index i < index j from ij)
  have inStrip (i : Fin 4) : p i 0∈I ∧ lower ≤ height f c.1 c.2 (p i 0) ∧
      height f c.1 c.2 (p i 0) ≤ lower+D := by
    obtain ⟨hp,hGraph⟩ := mem_onAffine.mp (selected i).1
    simpa only [mem_graphLine.mp hGraph, height] using strip (p i) hp
  have first := inc (show (0:Fin 4) < 1 by decide)
  have second := inc (show (1:Fin 4) < 2 by decide)
  have third := inc (show (2:Fin 4) < 3 by decide)
  rcases four_point_close_gap shape curvature width (inStrip 0).1 (inStrip 3).1
      first second third (inStrip 0).2.1 (inStrip 1).2.2 (inStrip 3).2.1 with h | h | h
  · exact ⟨p 0,p 1,(selected 0).1,(selected 1).1,first,h⟩
  · exact ⟨p 1,p 2,(selected 1).1,(selected 2).1,second,h⟩
  · exact ⟨p 2,p 3,(selected 2).1,(selected 3).1,third,h⟩

end Erdos101CurvedStrip

#print axioms Erdos101CurvedStrip.onAffine_ncard
#print axioms Erdos101CurvedStrip.graph_close_pair
