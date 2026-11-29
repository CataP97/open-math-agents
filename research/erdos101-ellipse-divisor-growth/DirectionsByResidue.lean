import FormBasis
import SquareResidues

/-! Count primitive norm representations through bounded change-of-basis matrices. -/

namespace Erdos101IntegralEllipses

open Finset

def normalCoefficient (F : Form) (p : IntPoint) : ℤ :=
  F.linear p (normalSecond F p)

def normalResidue (F : Form) (p : IntPoint) : ℕ := (normalCoefficient F p).toNat

noncomputable def basisBox (F : Form) : Finset (IntPoint × IntPoint) :=
  (directionBox F F.a ×ˢ directionBox F F.c).filter (fun pair =>
    F.eval pair.1=F.a ∧ F.linear pair.1 pair.2=F.b ∧ F.eval pair.2=F.c ∧
      determinant pair.1 pair.2=1)

theorem residue_is_root {F : Form} {p : IntPoint} {m : ℤ}
    (delta : 0 < F.discriminant) (positive : 0 < m)
    (primitive : Int.gcd p.1 p.2=1) (norm : F.eval p=m) :
    normalResidue F p∈squareRootsNeg (4*m.toNat) F.discriminant.toNat := by
  have mpos : 0 < F.eval p := norm ▸ positive
  obtain ⟨nonneg,small,root⟩ := normal_second_congruence mpos primitive
  change 0 ≤ normalCoefficient F p at nonneg
  change normalCoefficient F p < 2*F.eval p at small
  change 4*F.eval p ∣ (normalCoefficient F p)^2+F.discriminant at root
  rw [norm] at small root
  apply mem_filter.mpr
  refine ⟨mem_range.mpr ?_,?_⟩
  · unfold normalResidue
    omega
  · apply Int.natCast_dvd_natCast.mp
    push_cast
    rw [Int.toNat_of_nonneg positive.le, Int.toNat_of_nonneg delta.le,
      normalResidue,Int.toNat_of_nonneg nonneg]
    exact root

theorem basisMap_columns (p q r s v : IntPoint) :
    basisMap p q r s v =
      combination (basisMap p q r s (1,0)) (basisMap p q r s (0,1)) v.1 v.2 := by
  apply Prod.ext <;> simp [basisMap,combination,determinant] <;> ring

theorem determinant_basisMap_columns (p q r s : IntPoint) :
    determinant (basisMap p q r s (1,0)) (basisMap p q r s (0,1)) =
      determinant p q*determinant r s := by
  unfold basisMap combination determinant
  dsimp only
  ring

theorem basisMap_first {p q : IntPoint} (basis : determinant p q=1) (r s : IntPoint) :
    basisMap p q r s p=r := by
  have zero : determinant p p=0 := by unfold determinant; ring
  simp [basisMap,basis,zero,combination]

private theorem basis_fiber_bound {F : Form} {T : Finset IntPoint} {m : ℤ} {k : ℕ}
    (a : 0 < F.a) (delta : 0 < F.discriminant) (m0 : 0 < m)
    (good : ∀ p∈T, Int.gcd p.1 p.2=1 ∧ F.eval p=m ∧ normalResidue F p=k) :
    T.card ≤ (basisBox F).card := by
  classical
  by_cases empty : T.Nonempty
  · obtain ⟨p,hp⟩ := empty
    let q := normalSecond F p
    have pPrim := (good p hp).1
    have pNorm := (good p hp).2.1
    have pPos : 0 < F.eval p := pNorm ▸ m0
    have pB : 0 ≤ normalCoefficient F p := (normal_second_congruence pPos pPrim).1
    let transform := fun r => basisMap p q r (normalSecond F r)
    have preserves {r : IntPoint} (hr : r∈T) (v : IntPoint) : F.eval (transform r v)=F.eval v := by
      obtain ⟨rPrim,rNorm,rK⟩ := good r hr
      have rPos : 0 < F.eval r := rNorm ▸ m0
      have rB : 0 ≤ normalCoefficient F r := (normal_second_congruence rPos rPrim).1
      have coeff := congrArg (fun j : ℕ => (j:ℤ)) ((good p hp).2.2.trans rK.symm)
      change ((normalCoefficient F p).toNat:ℤ) = ((normalCoefficient F r).toNat:ℤ) at coeff
      rw [Int.toNat_of_nonneg pB,Int.toNat_of_nonneg rB] at coeff
      exact normal_basis_preserves pPos pPrim rPrim (pNorm.trans rNorm.symm) coeff v
    let pair := fun r => (transform r (1,0),transform r (0,1))
    have enters : Set.MapsTo pair (T : Set IntPoint) (basisBox F : Set (IntPoint × IntPoint)) := by
      intro r hr
      have v1 : F.eval (transform r (1,0))=F.a := by
        rw [preserves hr (1,0)]
        simp [Form.eval]
      have v2 : F.eval (transform r (0,1))=F.c := by
        rw [preserves hr (0,1)]
        simp [Form.eval]
      have mix := preserves hr (1,1)
      have combine : transform r (1,1) =
          combination (transform r (1,0)) (transform r (0,1)) 1 1 :=
        basisMap_columns _ _ _ _ _
      rw [combine,form_combination,v1,v2] at mix
      have cross : F.linear (transform r (1,0)) (transform r (0,1))=F.b := by
        simp [Form.eval] at mix
        omega
      have det : determinant (transform r (1,0)) (transform r (0,1))=1 := by
        change determinant (basisMap p q r (normalSecond F r) (1,0))
            (basisMap p q r (normalSecond F r) (0,1))=1
        rw [determinant_basisMap_columns,normal_second_det pPrim,
          normal_second_det (good r hr).1,one_mul]
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨direction_in_box a delta v1.le,direction_in_box a delta v2.le⟩,
        v1,cross,v2,det⟩
    have unique : Set.InjOn pair (T : Set IntPoint) := by
      intro u _ v _ same
      have first : transform u (1,0)=transform v (1,0) := congrArg Prod.fst same
      have second : transform u (0,1)=transform v (0,1) := congrArg Prod.snd same
      have from_first (r : IntPoint) : transform r p=r :=
        basisMap_first (normal_second_det (F:=F) pPrim) _ _
      calc
        u = transform u p := (from_first u).symm
        _ = combination (transform u (1,0)) (transform u (0,1)) p.1 p.2 :=
          basisMap_columns _ _ _ _ _
        _ = combination (transform v (1,0)) (transform v (0,1)) p.1 p.2 := by rw [first,second]
        _ = transform v p := (basisMap_columns _ _ _ _ _).symm
        _ = v := from_first v
    exact card_le_card_of_injOn pair enters unique
  · rw [Finset.not_nonempty_iff_eq_empty.mp empty,card_empty]
    exact Nat.zero_le _

theorem norm_directions_le_roots {F : Form} {T : Finset IntPoint} {m : ℤ}
    (a : 0 < F.a) (delta : 0 < F.discriminant) (m0 : 0 < m)
    (good : ∀ p∈T, Int.gcd p.1 p.2=1 ∧ F.eval p=m) :
    T.card ≤ (squareRootsNeg (4*m.toNat) F.discriminant.toNat).card*(basisBox F).card := by
  let R := squareRootsNeg (4*m.toNat) F.discriminant.toNat
  have all : T.filter (fun p => normalResidue F p∈R) = T := by
    apply filter_eq_self.mpr
    intro p hp
    exact residue_is_root delta m0 (good p hp).1 (good p hp).2
  rw [←all,←sum_card_fiberwise_eq_card_filter T R (normalResidue F)]
  calc
    _ ≤ ∑ _k∈R, (basisBox F).card := by
      apply sum_le_sum
      intro k _
      apply basis_fiber_bound a delta m0
      intro p hp
      obtain ⟨inside,eq⟩ := mem_filter.mp hp
      exact ⟨(good p inside).1,(good p inside).2,eq⟩
    _ = _ := Finset.sum_const_nat (fun _ _ => rfl)

theorem norm_directions_le_divisors {F : Form} {T : Finset IntPoint} {m : ℤ}
    (a : 0 < F.a) (delta : 0 < F.discriminant) (m0 : 0 < m)
    (good : ∀ p∈T, Int.gcd p.1 p.2=1 ∧ F.eval p=m) :
    T.card ≤ (4*m.toNat).divisors.card*(2*F.discriminant.toNat)*(basisBox F).card := by
  have bound := norm_directions_le_roots a delta m0 good
  have roots := square_residue_card (N:=4*m.toNat) (A:=F.discriminant.toNat) (by omega)
  exact bound.trans (Nat.mul_le_mul_right _ roots)

end Erdos101IntegralEllipses

#print axioms Erdos101IntegralEllipses.residue_is_root
#print axioms Erdos101IntegralEllipses.determinant_basisMap_columns
#print axioms Erdos101IntegralEllipses.norm_directions_le_roots
#print axioms Erdos101IntegralEllipses.norm_directions_le_divisors
