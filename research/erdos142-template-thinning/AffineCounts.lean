import AffineFrames

/-! Exact intersection moments over the invertible affine maps. -/

namespace Erdos142AffineThinning

open Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def affineIntersection (A S : Finset K) (g : AffineParameters K) : Finset K :=
  A ∩ S.map (affinePerm g).toEmbedding

/-- Each pair of points admits one translation for every nonzero multiplier. -/
theorem sum_affine_intersection_card (A S : Finset K) :
    (∑ g : AffineParameters K, (affineIntersection A S g).card) =
      S.card * A.card * Fintype.card {u : K // u ≠ 0} := by
  classical
  let multipliers := (univ : Finset {u : K // u ≠ 0})
  let src := (S ×ˢ A) ×ˢ multipliers
  let dst := (univ : Finset (AffineParameters K)).sigma (fun g => affineIntersection A S g)
  let toIndex (z : (K × K) × {u : K // u ≠ 0}) : Σ _ : AffineParameters K, K :=
    ⟨(z.2, z.1.2 - (z.2 : K)*z.1.1), z.1.2⟩
  have hSend (z : (K × K) × {u : K // u ≠ 0}) :
      affinePerm (toIndex z).1 z.1.1 = z.1.2 := by
    change (z.2 : K)*z.1.1 + (z.1.2 - (z.2 : K)*z.1.1) = z.1.2
    ring
  have hCard : src.card = dst.card := by
    refine card_bij (fun z _ => toIndex z) ?_ ?_ ?_
    · intro z hz
      obtain ⟨hPair, _⟩ := mem_product.mp hz
      obtain ⟨hs, ha⟩ := mem_product.mp hPair
      exact mem_sigma.mpr ⟨mem_univ _, mem_inter.mpr
        ⟨ha, mem_map.mpr ⟨z.1.1, hs, hSend z⟩⟩⟩
    · intro z _ w _ he
      have hParameter := congrArg Sigma.fst he
      have hTarget : z.1.2 = w.1.2 :=
        congrArg (fun p : Σ _ : AffineParameters K, K => p.2) he
      have hMultiplier : z.2 = w.2 := congrArg Prod.fst hParameter
      have hSource : z.1.1 = w.1.1 := by
        apply (affinePerm (toIndex z).1).injective
        calc
          _ = z.1.2 := hSend z
          _ = w.1.2 := hTarget
          _ = _ := by rw [hParameter]; exact (hSend w).symm
      exact Prod.ext (Prod.ext hSource hTarget) hMultiplier
    · rintro ⟨g, x⟩ h
      obtain ⟨hxA, hxS⟩ := mem_inter.mp (mem_sigma.mp h).2
      obtain ⟨s, hs, he⟩ := mem_map.mp hxS
      refine ⟨((s,x),g.1), mem_product.mpr ⟨mem_product.mpr ⟨hs,hxA⟩,mem_univ _⟩, ?_⟩
      have hPoint : affinePerm g s = x := he
      have hParameter : (g.1, x - (g.1 : K)*s) = g := by
        refine Prod.ext rfl ?_
        change x - (g.1 : K)*s = g.2
        rw [← hPoint, affine_perm_apply]
        ring
      change (⟨(g.1, x - (g.1 : K)*s), x⟩ : Σ _ : AffineParameters K, K) = ⟨g,x⟩
      rw [hParameter]
  calc
    _ = dst.card := (card_sigma _ _).symm
    _ = src.card := hCard.symm
    _ = _ := by simp [src, multipliers]

/-- Order and step restrictions may be imposed on target frames.
Each admissible source and target frame pair determines one affine map. -/
theorem sum_affine_frame_count (A S : Finset K) (k : ℕ)
    (allowed : K × K → Prop) [DecidablePred allowed] :
    (∑ g : AffineParameters K, ((frames (affineIntersection A S g) k).filter allowed).card) =
      (frames S k).card * ((frames A k).filter allowed).card := by
  classical
  let source := frames S k
  let targets := (frames A k).filter allowed
  let src := source ×ˢ targets
  let dst := (univ : Finset (AffineParameters K)).sigma
    (fun g => (frames (affineIntersection A S g) k).filter allowed)
  let toIndex (z : (K × K) × (K × K)) (hz : z ∈ src) : Σ _ : AffineParameters K, K × K :=
    ⟨betweenPairs z.1 z.2
      (mem_frames.mp (mem_product.mp hz).1).2.2.1
      (mem_frames.mp (mem_filter.mp (mem_product.mp hz).2).1).2.2.1, z.2⟩
  have hSend (z : (K × K) × (K × K)) (hz : z ∈ src) :
      (affinePerm (toIndex z hz).1 z.1.1, affinePerm (toIndex z hz).1 z.1.2) = z.2 := by
    let hs := (mem_frames.mp (mem_product.mp hz).1).2.2.1
    let ht := (mem_frames.mp (mem_filter.mp (mem_product.mp hz).2).1).2.2.1
    exact Prod.ext (between_pairs_first hs ht) (between_pairs_second hs ht)
  have hCard : src.card = dst.card := by
    refine card_bij toIndex ?_ ?_ ?_
    · intro z hz
      obtain ⟨hs, ht⟩ := mem_product.mp hz
      obtain ⟨ha, hAllowed⟩ := mem_filter.mp ht
      let g := (toIndex z hz).1
      have hMapped : z.2 ∈ frames (S.map (affinePerm g).toEmbedding) k := by
        have hImage : (affinePerm g z.1.1, affinePerm g z.1.2) = z.2 := hSend z hz
        exact hImage ▸ (affine_frame_iff g).mpr hs
      refine mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨?_, hAllowed⟩⟩
      change z.2 ∈ frames (A ∩ S.map (affinePerm g).toEmbedding) k
      rw [frames_intersection]
      exact mem_inter.mpr ⟨ha, hMapped⟩
    · intro z hz w hw he
      have hParameter := congrArg Sigma.fst he
      have hTarget : z.2 = w.2 :=
        congrArg (fun p : Σ _ : AffineParameters K, K × K => p.2) he
      have hSource : z.1 = w.1 := by
        have hImage := (hSend z hz).trans (hTarget.trans (hSend w hw).symm)
        rw [← hParameter] at hImage
        exact Prod.ext ((affinePerm (toIndex z hz).1).injective (congrArg Prod.fst hImage))
          ((affinePerm (toIndex z hz).1).injective (congrArg Prod.snd hImage))
      exact Prod.ext hSource hTarget
    · rintro ⟨g, t⟩ ht
      obtain ⟨hFrame, hAllowed⟩ := mem_filter.mp (mem_sigma.mp ht).2
      change t ∈ frames (A ∩ S.map (affinePerm g).toEmbedding) k at hFrame
      rw [frames_intersection] at hFrame
      obtain ⟨hA, hMapped⟩ := mem_inter.mp hFrame
      let s := ((affinePerm g).symm t.1, (affinePerm g).symm t.2)
      have hImage : (affinePerm g s.1, affinePerm g s.2) = t := by simp [s]
      have hs : s ∈ source := (affine_frame_iff g).mp (hImage.symm ▸ hMapped)
      have hPair : (s,t) ∈ src := mem_product.mpr ⟨hs, mem_filter.mpr ⟨hA,hAllowed⟩⟩
      refine ⟨(s,t), hPair, ?_⟩
      have hSendPair := hSend (s,t) hPair
      have hParameter : (toIndex (s,t) hPair).1 = g :=
        affine_parameters_eq_of_two_points (mem_frames.mp hs).2.2.1
          (congrArg Prod.fst (hSendPair.trans hImage.symm))
          (congrArg Prod.snd (hSendPair.trans hImage.symm))
      change (⟨(toIndex (s,t) hPair).1,t⟩ : Σ _ : AffineParameters K, K × K) = ⟨g,t⟩
      rw [hParameter]
  calc
    _ = dst.card := (card_sigma _ _).symm
    _ = src.card := hCard.symm
    _ = _ := card_product _ _

#print axioms sum_affine_intersection_card
#print axioms sum_affine_frame_count

end Erdos142AffineThinning
