import LocalSharpness

/-! Use the minimal carry blocks simultaneously at any prescribed finite prime set. -/

namespace Erdos396CarryBlocks

open Finset

theorem prefix_to_registered {p depth m : ℕ} (hp : p.Prime) :
    (carryPositions p depth m).card ≤
      ((Ico 1 (Nat.log p (2*m)+1)).filter (fun r => p^r ≤ 2*(m%p^r))).card := by
  apply card_le_card
  intro r hr
  obtain ⟨hpos, _, hc⟩ := mem_carryPositions.mp hr
  have hr' := Nat.le_log_of_pow_le hp.one_lt
    (hc.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _)))
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hpos,by omega⟩,hc⟩

theorem prescribed_block {p e x d q : ℕ} (hp : p.Prime) (he : 0 < e) (hd : d < x)
    (hq : q ∈ fullCarryResidues p e)
    (hx : x ≡ d + p^e*q [MOD p^(2*e)]) :
    (x-d).factorization p = e ∧ e ≤ (carryPositions p (2*e) (x-d)).card := by
  have hmod : x-d ≡ p^e*q [MOD p^(2*e)] := by
    apply Nat.ModEq.add_left_cancel' d
    rwa [Nat.add_sub_of_le hd.le]
  have hqe := mem_fullCarryResidues.mp hq
  have hnp : ¬ p ∣ q := by
    intro h
    have hz := hqe.2 1 (mem_Icc.mpr ⟨le_rfl, he⟩)
    rw [pow_one, Nat.mod_eq_zero_of_dvd h, mul_zero] at hz
    exact Nat.not_le_of_lt hp.pos hz
  have hpPow : 0 < p^e := Nat.pow_pos hp.pos
  have hpos : x-d ≠ 0 := by omega
  have hq0 : q ≠ 0 := fun h => hnp (h.symm ▸ dvd_zero p)
  have hv0 : (p^e*q).factorization p = e := by
    rw [Nat.factorization_mul hpPow.ne' hq0, Finsupp.add_apply, Nat.factorization_pow_self hp,
      Nat.factorization_eq_zero_of_not_dvd hnp, add_zero]
  have hlo : p^e ∣ x-d :=
    (hmod.dvd_iff (pow_dvd_pow p (show e ≤ 2*e by omega))).mpr (dvd_mul_right _ _)
  have hhi : ¬ p^(e+1) ∣ x-d := by
    intro h
    have hpD := (hmod.dvd_iff (pow_dvd_pow p (show e+1 ≤ 2*e by omega))).mp h
    have hf := (hp.pow_dvd_iff_le_factorization (mul_ne_zero hpPow.ne' hq0)).mp hpD
    omega
  have hv : (x-d).factorization p = e := by
    have hA := (hp.pow_dvd_iff_le_factorization hpos).mp hlo
    by_contra heq
    exact hhi ((hp.pow_dvd_iff_le_factorization hpos).mpr (by omega))
  have hfiltered : carryPositions p (2*e) (x-d) = carryPositions p (2*e) (p^e*q) := by
    ext r
    rw [mem_carryPositions, mem_carryPositions]
    constructor
    · rintro ⟨hr1, hr2, hr⟩
      have val : (x-d)%p^r = (p^e*q)%p^r := Nat.ModEq.of_dvd (pow_dvd_pow p hr2) hmod
      exact ⟨hr1, hr2, by simpa only [val] using hr⟩
    · rintro ⟨hr1, hr2, hr⟩
      have val : (x-d)%p^r = (p^e*q)%p^r := Nat.ModEq.of_dvd (pow_dvd_pow p hr2) hmod
      exact ⟨hr1, hr2, by simpa only [val] using hr⟩
  refine ⟨hv, ?_⟩
  rw [hfiltered]
  apply (shortest_prefix_iff hp.two_le).mpr
  rwa [Nat.mod_eq_of_lt hqe.1]

/-- For fixed offsets and demands, the minimal-prefix carry conditions are
compatible with factorial-square alignment and arbitrarily large endpoints. -/
theorem aligned_finite_blocks {L : ℕ} (hL : 2 ≤ L) {P : Finset ℕ}
    {d e : ℕ → ℕ} (hP : ∀ p ∈ P, p.Prime ∧ L < p)
    (hd : ∀ p ∈ P, 0 < d p ∧ d p ≤ L) (he : ∀ p ∈ P, 0 < e p) (B : ℕ) :
    ∃ x : ℕ, L+1 ≤ x ∧ B ≤ x ∧ L.factorial^2 ∣ x ∧
      ∀ p ∈ P, (x-d p).factorization p = e p ∧
        e p ≤ (carryPositions p (2*e p) (x-d p)).card := by
  classical
  let A := L.factorial^2
  let U := insert 0 P
  let D (p : ℕ) := if p = 0 then A else p^(2*e p)
  let R (p : ℕ) := if p = 0 then 0 else d p + firstRow p (e p)
  have Apos : 0 < A := Nat.pow_pos (Nat.factorial_pos _)
  have hA (p) (hp : p ∈ P) : A.Coprime p := by
    obtain ⟨hprime,hlarge⟩ := hP p hp
    have hc : p.Coprime L.factorial :=
      hprime.coprime_iff_not_dvd.mpr (fun h => (Nat.not_le_of_lt hlarge) (hprime.dvd_factorial.mp h))
    exact hc.symm.pow_left _
  have hD (p) (hp : p ∈ U) : 0 < D p := by
    rcases mem_insert.mp hp with rfl | hp
    · simpa only [D, if_pos rfl] using Apos
    · have hp' := (hP p hp).1.pos
      simpa only [D, if_neg hp'.ne'] using Nat.pow_pos (n := 2*e p) hp'
  have hcop : (U : Set ℕ).Pairwise (Function.onFun Nat.Coprime D) := by
    intro p hp q hq hne
    by_cases hp0 : p = 0
    · subst p
      have hq0 : q ≠ 0 := hne.symm
      have hqP := (mem_insert.mp hq).resolve_left hq0
      simpa only [Function.onFun, D, if_pos rfl, if_neg hq0] using (hA q hqP).pow_right (2*e q)
    · have hpP := (mem_insert.mp hp).resolve_left hp0
      by_cases hq0 : q = 0
      · subst q
        simpa only [Function.onFun, D, if_pos rfl, if_neg hp0] using ((hA p hpP).pow_right (2*e p)).symm
      · have hqP := (mem_insert.mp hq).resolve_left hq0
        have hc := (Nat.coprime_primes (hP p hpP).1 (hP q hqP).1).mpr hne
        simpa only [Function.onFun, D, if_neg hp0, if_neg hq0] using hc.pow (2*e p) (2*e q)
  let out := Nat.chineseRemainderOfFinset R D U (fun p hp => (hD p hp).ne') hcop
  let M := ∏ p ∈ U, D p
  have hM : 0 < M := prod_pos hD
  let x := out.val + M*(L+B+1)
  have hbig : L+B+1 ≤ x := (Nat.le_mul_of_pos_left _ hM).trans (Nat.le_add_left _ _)
  have hcong (p) (hp : p ∈ U) : x ≡ R p [MOD D p] := by
    have hey : M*(L+B+1) ≡ 0 [MOD D p] :=
      Nat.modEq_zero_iff_dvd.mpr ((dvd_prod_of_mem D hp).mul_right _)
    simpa only [x, add_zero] using (out.property p hp).add hey
  have hzero : x ≡ 0 [MOD A] := by
    simpa only [R,D,if_pos rfl] using hcong 0 (mem_insert_self _ _)
  refine ⟨x,by omega,by omega,Nat.modEq_zero_iff_dvd.mp hzero,?_⟩
  intro p hp
  obtain ⟨hprime,hlarge⟩ := hP p hp
  have hp0 := hprime.pos.ne'
  have hp2 : p ≠ 2 := by omega
  have hloc : x ≡ d p + p^(e p)*midpoint p (e p) [MOD p^(2*e p)] := by
    simpa only [R,D,if_neg hp0,firstRow] using hcong p (mem_insert_of_mem hp)
  exact prescribed_block hprime (he p hp) (by have := (hd p hp).2; omega)
    (midpoint_carries hprime.two_le (hprime.odd_of_ne_two hp2) (he p hp)) hloc

#print axioms prefix_to_registered
#print axioms prescribed_block
#print axioms aligned_finite_blocks

end Erdos396CarryBlocks
