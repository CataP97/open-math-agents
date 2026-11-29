import AffineCounts

/-! The first two affine intersection moments control the thinning ratio. -/

namespace Erdos142AffineThinning

open Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Ordered pairs in the intersections account for the second factorial moment. -/
theorem sum_affine_second_moment (A S : Finset K) :
    (∑ g : AffineParameters K,
      (affineIntersection A S g).card * ((affineIntersection A S g).card-1)) =
      (S.card*(S.card-1)) * (A.card*(A.card-1)) := by
  have h := sum_affine_frame_count A S 2 (fun _ => True)
  simpa [frames_two, offDiag_card, Nat.mul_sub_one] using h

private theorem square_eq_self_add_factorial (k : ℕ) :
    k^2 = k+k*(k-1) := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [Nat.succ_sub_one]
    ring

/-- There is a nonempty affine intersection with a bounded joint ratio.
The exact first and second moments give the denominator in this bound. -/
theorem exists_affine_thinning_ratio (A S : Finset K) (hA : A.Nonempty) (hS : S.Nonempty)
    (allowed : K × K → Prop) [DecidablePred allowed] :
    let M1 := S.card*A.card*Fintype.card {u : K // u ≠ 0}
    let M2 := (S.card*(S.card-1)) * (A.card*(A.card-1))
    let T := (frames S 3).card * ((frames A 3).filter allowed).card
    ∃ g : AffineParameters K, 0 < (affineIntersection A S g).card ∧
      (M1+M2)^2 *
        ((affineIntersection A S g).card + ((frames (affineIntersection A S g) 3).filter allowed).card)
        ≤ M1*(M1+T)*(affineIntersection A S g).card^3 := by
  let M1 := S.card*A.card*Fintype.card {u : K // u ≠ 0}
  let M2 := (S.card*(S.card-1)) * (A.card*(A.card-1))
  let T := (frames S 3).card * ((frames A 3).filter allowed).card
  let size := fun g : AffineParameters K => (affineIntersection A S g).card
  let cost := fun g : AffineParameters K => size g +
    ((frames (affineIntersection A S g) 3).filter allowed).card
  change ∃ g : AffineParameters K, 0 < size g ∧
    (M1+M2)^2 * cost g ≤ M1*(M1+T)*(size g)^3
  have hFirst : (∑ g : AffineParameters K, size g) = M1 := sum_affine_intersection_card A S
  have hSecond : (∑ g : AffineParameters K, (size g)^2) = M1+M2 := by
    calc
      _ = ∑ g : AffineParameters K, (size g + size g*(size g-1)) := by
        exact sum_congr rfl (fun g _ => square_eq_self_add_factorial (size g))
      _ = _ := by rw [sum_add_distrib, hFirst, sum_affine_second_moment A S]
  have hTotal : (∑ g : AffineParameters K, cost g) = M1+T := by
    simp only [cost, sum_add_distrib, hFirst, sum_affine_frame_count A S 3 allowed, T]
  have hDenominator :
      (M1+M2)^2 ≤ M1*(∑ g : AffineParameters K, (size g)^3) := by
    rw [← hSecond, ← hFirst]
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) (fun g _ => ?_)
    exact le_of_eq (by ring)
  obtain ⟨a,ha⟩ := hA
  obtain ⟨s,hs⟩ := hS
  let g₀ : AffineParameters K := ⟨⟨1,one_ne_zero⟩,a-s⟩
  have hG : 0 < size g₀ := by
    apply card_pos.mpr
    refine ⟨a, mem_inter.mpr ⟨ha, mem_map.mpr ⟨s,hs,?_⟩⟩⟩
    change affinePerm g₀ s = a
    simp [g₀, affine_perm_apply]
  by_contra hNot
  have hStrict (g : AffineParameters K) (hPos : 0 < size g) :
      M1*(M1+T)*(size g)^3 < (M1+M2)^2*cost g :=
    lt_of_not_ge (fun h => hNot ⟨g, hPos, h⟩)
  have hLe (g : AffineParameters K) (_ : g ∈ univ) :
      M1*(M1+T)*(size g)^3 ≤ (M1+M2)^2*cost g := by
    by_cases h : size g = 0
    · simp [h]
    · exact (hStrict g (Nat.pos_of_ne_zero h)).le
  have hSum := sum_lt_sum hLe ⟨g₀, mem_univ _, hStrict g₀ hG⟩
  simp only [← mul_sum, hTotal] at hSum
  have hOther :
      (M1+M2)^2*(M1+T) ≤ M1*(M1+T)*(∑ g : AffineParameters K, (size g)^3) := by
    calc
      _ ≤ (M1*(∑ g : AffineParameters K, (size g)^3))*(M1+T) :=
        Nat.mul_le_mul_right _ hDenominator
      _ = _ := by ac_rfl
  exact (not_lt_of_ge hOther) hSum

#print axioms sum_affine_second_moment
#print axioms exists_affine_thinning_ratio

end Erdos142AffineThinning
