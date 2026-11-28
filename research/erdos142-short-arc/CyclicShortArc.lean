import ShortArc

namespace Erdos142ShortArc

private theorem step_representatives {p : ℕ} {m q : ℤ}
    (hq : 0 ≤ q) (hqp : q < p) (hma : -(p : ℤ) < m) (hmb : m < p)
    (hMod : (m : ZMod p) = (q : ZMod p)) :
    m = q ∨ m = q - (p : ℤ) := by
  have hResidue := (ZMod.intCast_eq_intCast_iff' m q p).mp hMod
  rw [Int.emod_eq_of_lt hq hqp] at hResidue
  by_cases h : 0 ≤ m
  · exact Or.inl ((Int.emod_eq_of_lt h hmb).symm.trans hResidue)
  · have hShift : m + (p : ℤ) = q := calc
      m + (p : ℤ) = (m + (p : ℤ)) % (p : ℤ) :=
        (Int.emod_eq_of_lt (by omega) (by omega)).symm
      _ = m % (p : ℤ) := by rw [Int.add_emod, Int.emod_self, add_zero, Int.emod_emod]
      _ = q := hResidue
    exact Or.inr (by omega)

/-- The representatives of a cyclic progression in a short arc form an
integer progression in their given order. The step can be negative. -/
theorem integer_progression_of_cyclic_short_arc {p k : ℕ} {L : ℤ} {x : ℕ → ℤ}
    (hp : Odd p) (hk : 3 ≤ k)
    (hShort : 3 * L < 2 * (p : ℤ))
    (hBound : L < ((p : ℤ) - 1) / 2 + (((k - 1) / 2 : ℕ) : ℤ))
    (hX : ∀ i < k, 0 ≤ x i ∧ x i ≤ L)
    (a d : ZMod p) (hd : d ≠ 0)
    (hMod : ∀ i < k, (x i : ZMod p) = a + (i : ZMod p) * d) :
    ∃ e : ℤ, e ≠ 0 ∧ ∀ i < k, x i = x 0 + (i : ℤ) * e := by
  let : NeZero p := ⟨hp.pos.ne'⟩
  let q : ℤ := (d.val : ℤ)
  have hq : 0 < q := by
    dsimp [q]
    exact_mod_cast Nat.pos_of_ne_zero ((ZMod.val_ne_zero d).mpr hd)
  have hqp : q < (p : ℤ) := by
    dsimp [q]
    exact_mod_cast d.val_lt
  have hqCast : (q : ZMod p) = d := by
    dsimp [q]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hpInt : Odd (p : ℤ) := by
    obtain ⟨u, hu⟩ := hp
    exact ⟨u, by exact_mod_cast hu⟩
  apply constant_step_of_short_arc hpInt hq hqp hk hShort hBound hX
  intro i hi
  have hFrom := hX i (by omega)
  have hTo := hX (i + 1) hi
  apply step_representatives hq.le hqp (by omega) (by omega)
  rw [Int.cast_sub, hMod _ hi, hMod _ (by omega), hqCast, Nat.cast_add, Nat.cast_one]
  ring

/-- A cyclic progression contained in the image of an integer interval
lifts to a natural progression after reversing its order when needed. -/
theorem short_arc_cyclic_ap_to_nat {p k N : ℕ}
    (hp : Odd p) (hk : 3 ≤ k)
    (hShort : 3 * ((N : ℤ) - 1) < 2 * (p : ℤ))
    (hBound : (N : ℤ) - 1 < ((p : ℤ) - 1) / 2 + (((k - 1) / 2 : ℕ) : ℤ))
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (a d : ZMod p) (hd : d ≠ 0)
    (hMod : ∀ i < k, a + (i : ZMod p) * d ∈ S.image (fun n : ℕ => (n : ZMod p))) :
    ∃ b e : ℕ, 0 < e ∧ ∀ i < k, b + i * e ∈ S := by
  classical
  have hReps (i : ℕ) (hi : i < k) :
      ∃ n ∈ S, (n : ZMod p) = a + (i : ZMod p) * d :=
    Finset.mem_image.mp (hMod i hi)
  let n (i : ℕ) : ℕ := if hi : i < k then (hReps i hi).choose else 0
  have hn (i : ℕ) (hi : i < k) : n i ∈ S ∧
      (n i : ZMod p) = a + (i : ZMod p) * d := by
    rw [show n i = (hReps i hi).choose by simp [n, hi]]
    exact (hReps i hi).choose_spec
  let x (i : ℕ) : ℤ := (n i : ℤ) - 1
  have hx (i : ℕ) (hi : i < k) : 0 ≤ x i ∧ x i ≤ (N : ℤ) - 1 := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hS (hn i hi).1)
    dsimp [x]
    omega
  have hxMod (i : ℕ) (hi : i < k) : (x i : ZMod p) = a - 1 + (i : ZMod p) * d := by
    rw [show x i = (n i : ℤ) - 1 by rfl, Int.cast_sub, Int.cast_natCast, Int.cast_one, (hn i hi).2]
    ring
  obtain ⟨e, he, hEq⟩ :=
    integer_progression_of_cyclic_short_arc hp hk hShort hBound hx (a - 1) d hd hxMod
  by_cases hePos : 0 < e
  · refine ⟨n 0, e.toNat, by omega, fun i hi => ?_⟩
    have hCast : (e.toNat : ℤ) = e := Int.toNat_of_nonneg hePos.le
    have hInt : (n i : ℤ) = (n 0 : ℤ) + (i : ℤ) * (e.toNat : ℤ) := by
      rw [hCast]
      have hTerm := hEq i hi
      dsimp only [x] at hTerm
      linear_combination hTerm
    have hNat : n i = n 0 + i * e.toNat := by exact_mod_cast hInt
    rw [← hNat]
    exact (hn i hi).1
  · have heNeg : 0 < -e := by omega
    refine ⟨n (k - 1), (-e).toNat, by omega, fun i hi => ?_⟩
    let j := k - 1 - i
    have hj : j < k := by dsimp [j]; omega
    have hLast : k - 1 < k := by omega
    have hjCast : (j : ℤ) = ((k - 1 : ℕ) : ℤ) - (i : ℤ) := by
      dsimp [j]
      exact Int.ofNat_sub (by omega)
    have hLastEq := hEq (k - 1) hLast
    have hRevEq := hEq j hj
    dsimp only [x] at hLastEq hRevEq
    have hInt : (n j : ℤ) = (n (k - 1) : ℤ) + (i : ℤ) * ((-e).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg heNeg.le]
      rw [hjCast] at hRevEq
      linear_combination hRevEq - hLastEq
    have hNat : n j = n (k - 1) + i * (-e).toNat := by exact_mod_cast hInt
    rw [← hNat]
    exact (hn j hj).1

#print axioms integer_progression_of_cyclic_short_arc
#print axioms short_arc_cyclic_ap_to_nat

end Erdos142ShortArc
