import ShortArc
import DistinctSpan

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

private theorem cyclic_differences_of_interval {p k : ℕ} {L : ℤ} {x : ℕ → ℤ}
    (hp : 0 < p) (hSpan : L < (p : ℤ))
    (hX : ∀ i < k, 0 ≤ x i ∧ x i ≤ L)
    (a d : ZMod p) (hd : d ≠ 0)
    (hMod : ∀ i < k, (x i : ZMod p) = a + (i : ZMod p) * d) :
    ∃ q : ℤ, 0 < q ∧ q < (p : ℤ) ∧
      ∀ i, i+1 < k → x (i+1)-x i=q ∨ x (i+1)-x i=q-(p : ℤ) := by
  let : NeZero p := ⟨hp.ne'⟩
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
  refine ⟨q, hq, hqp, fun i hi => ?_⟩
  have hFrom := hX i (by omega)
  have hTo := hX (i + 1) hi
  apply step_representatives hq.le hqp (by omega) (by omega)
  rw [Int.cast_sub, hMod _ hi, hMod _ (by omega), hqCast, Nat.cast_add, Nat.cast_one]
  ring

private theorem odd_cast {p : ℕ} (hp : Odd p) : Odd (p : ℤ) := by
  obtain ⟨u, hu⟩ := hp
  exact ⟨u, by exact_mod_cast hu⟩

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
  have hP : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  obtain ⟨q, hq, hqp, hStep⟩ := cyclic_differences_of_interval hp.pos (by omega) hX a d hd hMod
  exact constant_step_of_short_arc (odd_cast hp) hq hqp hk hShort hBound hX hStep

/-- For distinct representatives the sharp bound alone prevents wrapping. -/
theorem integer_progression_of_distinct_cyclic_arc {p k : ℕ} {L : ℤ} {x : ℕ → ℤ}
    (hp : Odd p) (hk : 3 ≤ k) (hkP : k ≤ p)
    (hBound : L < ((p : ℤ) - 1) / 2 + (((k - 1) / 2 : ℕ) : ℤ))
    (hX : ∀ i < k, 0 ≤ x i ∧ x i ≤ L) (hInj : Set.InjOn x {i | i < k})
    (a d : ZMod p) (hd : d ≠ 0)
    (hMod : ∀ i < k, (x i : ZMod p) = a + (i : ZMod p) * d) :
    ∃ e : ℤ, e ≠ 0 ∧ ∀ i < k, x i = x 0 + (i : ℤ) * e := by
  have hSpan : L < (p : ℤ) := by omega
  obtain ⟨q, hq, hqp, hStep⟩ := cyclic_differences_of_interval hp.pos hSpan hX a d hd hMod
  exact constant_step_of_no_wrapping hq hqp hStep (fun h =>
    hBound.not_ge (span_of_distinct_wrapping (odd_cast hp) hk hX hInj hStep h))

private theorem interval_representatives {p k N : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (a d : ZMod p)
    (hMod : ∀ i < k, a + (i : ZMod p) * d ∈ S.image (fun n : ℕ => (n : ZMod p))) :
    ∃ n : ℕ → ℕ, (∀ i < k, n i ∈ S) ∧
      (∀ i < k, 0 ≤ ((n i : ℤ) - 1) ∧ (n i : ℤ) - 1 ≤ (N : ℤ) - 1) ∧
      (∀ i < k, (((n i : ℤ) - 1 : ℤ) : ZMod p) = a - 1 + (i : ZMod p) * d) := by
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
  exact ⟨n, fun i hi => (hn i hi).1, hx, hxMod⟩

private theorem natural_progression_from_ordered_lift {k : ℕ} {S : Finset ℕ}
    {n : ℕ → ℕ} {e : ℤ} (hk : 3 ≤ k) (hMem : ∀ i < k, n i ∈ S) (he : e ≠ 0)
    (hEq : ∀ i < k, (n i : ℤ) - 1 = (n 0 : ℤ) - 1 + (i : ℤ) * e) :
    ∃ b e : ℕ, 0 < e ∧ ∀ i < k, b + i * e ∈ S := by
  by_cases hePos : 0 < e
  · refine ⟨n 0, e.toNat, by omega, fun i hi => ?_⟩
    have hCast : (e.toNat : ℤ) = e := Int.toNat_of_nonneg hePos.le
    have hInt : (n i : ℤ) = (n 0 : ℤ) + (i : ℤ) * (e.toNat : ℤ) := by
      rw [hCast]
      have hTerm := hEq i hi
      linear_combination hTerm
    have hNat : n i = n 0 + i * e.toNat := by exact_mod_cast hInt
    rw [← hNat]
    exact hMem i hi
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
    have hInt : (n j : ℤ) = (n (k - 1) : ℤ) + (i : ℤ) * ((-e).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg heNeg.le]
      rw [hjCast] at hRevEq
      linear_combination hRevEq - hLastEq
    have hNat : n j = n (k - 1) + i * (-e).toNat := by exact_mod_cast hInt
    rw [← hNat]
    exact hMem j hj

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
  obtain ⟨n, hMem, hRange, hModShift⟩ := interval_representatives hS a d hMod
  obtain ⟨e, he, hEq⟩ :=
    integer_progression_of_cyclic_short_arc hp hk hShort hBound hRange (a - 1) d hd hModShift
  exact natural_progression_from_ordered_lift hk hMem he hEq

/-- The sharp interval bound lifts every cyclic progression of distinct terms. -/
theorem distinct_arc_cyclic_ap_to_nat {p k N : ℕ}
    (hp : Odd p) (hk : 3 ≤ k) (hkP : k ≤ p)
    (hBound : (N : ℤ) - 1 < ((p : ℤ) - 1) / 2 + (((k - 1) / 2 : ℕ) : ℤ))
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (a d : ZMod p) (hd : d ≠ 0)
    (hMod : ∀ i < k, a + (i : ZMod p) * d ∈ S.image (fun n : ℕ => (n : ZMod p)))
    (hInj : Set.InjOn (fun i : ℕ => a + (i : ZMod p) * d) {i | i < k}) :
    ∃ b e : ℕ, 0 < e ∧ ∀ i < k, b + i * e ∈ S := by
  obtain ⟨n, hMem, hRange, hModShift⟩ := interval_representatives hS a d hMod
  have hRep : Set.InjOn (fun i : ℕ => (n i : ℤ) - 1) {i | i < k} := by
    intro i hi j hj he
    have hCast := congrArg (fun z : ℤ => (z : ZMod p)) he
    change (((n i : ℤ) - 1 : ℤ) : ZMod p) = (((n j : ℤ) - 1 : ℤ) : ZMod p) at hCast
    rw [hModShift i hi, hModShift j hj] at hCast
    apply hInj hi hj
    change a + (i : ZMod p) * d = a + (j : ZMod p) * d
    linear_combination hCast
  obtain ⟨e, he, hEq⟩ :=
    integer_progression_of_distinct_cyclic_arc hp hk hkP hBound hRange hRep (a - 1) d hd hModShift
  exact natural_progression_from_ordered_lift hk hMem he hEq

/-- Over an odd prime modulus a nonzero step already gives distinct terms
when the length is at most the modulus. -/
theorem prime_arc_cyclic_ap_to_nat {p k N : ℕ}
    (hp : p.Prime) (hk : 3 ≤ k) (hkP : k ≤ p)
    (hBound : (N : ℤ) - 1 < ((p : ℤ) - 1) / 2 + (((k - 1) / 2 : ℕ) : ℤ))
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (a d : ZMod p) (hd : d ≠ 0)
    (hMod : ∀ i < k, a + (i : ZMod p) * d ∈ S.image (fun n : ℕ => (n : ZMod p))) :
    ∃ b e : ℕ, 0 < e ∧ ∀ i < k, b + i * e ∈ S := by
  let : Fact p.Prime := ⟨hp⟩
  have hInj : Set.InjOn (fun i : ℕ => a + (i : ZMod p) * d) {i | i < k} := by
    intro i hi j hj he
    have hiP : i < p := (show i < k from hi).trans_le hkP
    have hjP : j < p := (show j < k from hj).trans_le hkP
    have hCast : (i : ZMod p) = (j : ZMod p) := mul_right_cancel₀ hd (add_left_cancel he)
    have hVal := congrArg ZMod.val hCast
    simpa only [ZMod.val_natCast_of_lt hiP, ZMod.val_natCast_of_lt hjP] using hVal
  exact distinct_arc_cyclic_ap_to_nat (hp.odd_of_ne_two (by omega)) hk hkP
    hBound S hS a d hd hMod hInj

#print axioms integer_progression_of_cyclic_short_arc
#print axioms short_arc_cyclic_ap_to_nat
#print axioms integer_progression_of_distinct_cyclic_arc
#print axioms distinct_arc_cyclic_ap_to_nat
#print axioms prime_arc_cyclic_ap_to_nat

end Erdos142ShortArc
