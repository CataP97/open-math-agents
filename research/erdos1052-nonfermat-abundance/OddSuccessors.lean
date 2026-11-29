import Mathlib

/-! The first dyadic residue above one forces an external successor factor. -/

namespace Erdos1052NonFermat

open Finset

theorem successor_exits_progression {k p : ℕ} (kPos : 0 < k)
    (source : p ≡ 4*k+1 [MOD 8*k]) :
    ∃ r, r.Prime ∧ r≠2 ∧ r ∣ p+1 ∧ ¬ r ≡ 1 [MOD 4*k] := by
  have summed : p+1 ≡ 4*k+2 [MOD 8*k] := by
    simpa only [Nat.add_assoc] using source.add_right 1
  have even : 2 ∣ p+1 := by
    have parity : (p+1)%2 = (4*k+2)%2 :=
      summed.of_dvd (show 2 ∣ 8*k by refine ⟨4*k,?_⟩; ring)
    exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  let M := (p+1)/2
  have half : M ≡ 2*k+1 [MOD 4*k] := by
    apply Nat.ModEq.mul_left_cancel' (c:=2) (by decide)
    simpa only [M, Nat.mul_div_cancel' even, show 2*(2*k+1)=4*k+2 by ring,
      show (2:ℕ)*(4*k)=8*k by ring] using summed
  have mnz : M≠0 := by
    intro mz
    have eq : 2*M = p+1 := Nat.mul_div_cancel' even
    omega
  have mOdd : ¬ 2 ∣ M := by
    have parity : M%2 = (2*k+1)%2 :=
      half.of_dvd (show 2 ∣ 4*k by refine ⟨2*k,?_⟩; ring)
    intro dv
    have modz := Nat.dvd_iff_mod_eq_zero.mp dv
    omega
  by_contra! none
  have normals (r : ℕ) (hr : r ∈ M.primeFactors) : (r:ZMod (4*k)) = 1 := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hr
    have ne2 : r≠2 := fun h => mOdd (h ▸ dv)
    have full : r ∣ p+1 := dv.trans (Nat.div_dvd_of_dvd even)
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff r 1 (4*k)).mpr (none r pr ne2 full)
  have prodEq : (∏ r ∈ M.primeFactors, r^M.factorization r) = M :=
    (Nat.prod_factorization_eq_prod_primeFactors (n:=M) (· ^ ·)).symm.trans
      (Nat.prod_factorization_pow_eq_self mnz)
  have mz : (M:ZMod (4*k)) = 1 := calc
    _ = ((∏ r ∈ M.primeFactors, r^M.factorization r : ℕ):ZMod (4*k)) :=
      congrArg (fun x : ℕ => (x:ZMod (4*k))) prodEq.symm
    _ = _ := by
      push_cast
      exact prod_eq_one (fun r hr => by rw [normals r hr,one_pow])
  have equal : M ≡ 1 [MOD 4*k] :=
    (ZMod.natCast_eq_natCast_iff M 1 (4*k)).mp (by simpa using mz)
  have clash : 1%(4*k) = (2*k+1)%(4*k) := equal.symm.trans half
  rw [Nat.mod_eq_of_lt (show 1 < 4*k by omega),
      Nat.mod_eq_of_lt (show 2*k+1 < 4*k by omega)] at clash
  omega

end Erdos1052NonFermat

#print axioms Erdos1052NonFermat.successor_exits_progression
