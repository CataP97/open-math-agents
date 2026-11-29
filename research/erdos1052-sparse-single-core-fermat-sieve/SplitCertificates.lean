import SeedSplits

/-! The split certificates in the signed notes of @ubuwaits. -/

namespace Erdos1052FermatProgression

open Finset

set_option maxRecDepth 8192 in
theorem seven_split_indices {v p : ℕ} {S : Finset ℕ}
    (index : v ∈ ({9,11,12,13,15,18,19} : Finset ℕ)) : ¬ SeedSupport v p S := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at index
  rcases index with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact disjoint_split_impossible (A := 2424833) (B := 7455602825647884208337395736200454918783366342657)
      (by decide) (fermat_dvd_from_mod (by decide +kernel)) (fermat_dvd_from_mod (by decide +kernel))
      (by decide) (by decide) (by decide +kernel)
  · exact disjoint_split_impossible (A := 974849) (B := 3560841906445833920513)
      (by decide) (fermat_dvd_from_mod (by decide +kernel)) (fermat_dvd_from_mod (by decide +kernel))
      (by decide) (by decide) (by decide +kernel)
  · exact disjoint_split_impossible (A := 114689) (B := 26017793)
      (by decide) (fermat_dvd_from_mod (by decide +kernel)) (fermat_dvd_from_mod (by decide +kernel))
      (by decide) (by decide) (by decide +kernel)
  · exact disjoint_split_impossible (A := 2710954639361) (B := 2663848877152141313)
      (by decide) (fermat_dvd_from_mod (by decide +kernel)) (fermat_dvd_from_mod (by decide +kernel))
      (by decide) (by decide) (by decide +kernel)
  · exact disjoint_split_impossible (A := 2327042503868417) (B := 168768817029516972383024127016961)
      (by decide) (fermat_dvd_from_mod (by decide +kernel)) (fermat_dvd_from_mod (by decide +kernel))
      (by decide) (by decide) (by decide +kernel)
  · exact disjoint_split_impossible (A := 13631489) (B := 81274690703860512587777)
      (by decide) (fermat_dvd_from_mod (by decide +kernel)) (fermat_dvd_from_mod (by decide +kernel))
      (by decide) (by decide) (by decide +kernel)
  · exact disjoint_split_impossible (A := 70525124609) (B := 37590055514133754286524446080499713)
      (by decide) (fermat_dvd_from_mod (by decide +kernel)) (fermat_dvd_from_mod (by decide +kernel))
      (by decide) (by decide) (by decide +kernel)

end Erdos1052FermatProgression

#print axioms Erdos1052FermatProgression.seven_split_indices
