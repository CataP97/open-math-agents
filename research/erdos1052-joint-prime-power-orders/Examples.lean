import JointOrder

/-! A feasible pair of prime-power demands and an incompatible pair of demands. -/

namespace Erdos1052JointSupply

open Finset

private theorem certify_order {m q o : ℕ} (positive : 0 < o)
    (h : (q : ZMod m)^o = 1)
    (finite : ∀ p : Fin (o+1), p.val.Prime → p.val ∣ o →
      (q : ZMod m)^(o / p.val) ≠ 1) :
    orderOf (q : ZMod m) = o := by
  refine orderOf_eq_of_pow_and_pow_div_prime positive h (fun p hp hd => ?_)
  exact finite ⟨p, Nat.lt_succ_of_le (Nat.le_of_dvd positive hd)⟩ hp hd

theorem two_prime_powers (e : ℕ) :
    (25 ∣ 1+2^e ∧ 169 ∣ 1+2^e) ↔ OddMultiple 390 e := by
  have order5 : orderOf ((2 : ℕ) : ZMod (5^2)) = 20 :=
    certify_order (by decide) (by decide +kernel) (by decide +kernel)
  have order13 : orderOf ((2 : ℕ) : ZMod (13^2)) = 156 :=
    certify_order (by decide) (by decide +kernel) (by decide +kernel)
  have half5 : halfOrder 2 5 2 = 10 := by
    unfold halfOrder
    rw [order5]
  have half13 : halfOrder 2 13 2 = 78 := by
    unfold halfOrder
    rw [order13]
  have h5 : 25 ∣ 1+2^e ↔ OddMultiple 10 e := by
    have h := single_supply (q:=2) (p:=5) (k:=2) (e:=e)
      (by decide) (by decide) (by decide)
    rw [half5, order5] at h
    norm_num at h
    exact h
  have h13 : 169 ∣ 1+2^e ↔ OddMultiple 78 e := by
    have h := single_supply (q:=2) (p:=13) (k:=2) (e:=e)
      (by decide) (by decide) (by decide)
    rw [half13, order13] at h
    norm_num at h
    exact h
  rw [h5, h13]
  let S : Finset ℕ := {10,78}
  have positive : ∀ i ∈ S, 0 < i := by decide +kernel
  have uniform : ∀ i ∈ S, ∀ j ∈ S, i.factorization 2 = j.factorization 2 := by
    decide +kernel
  have lcm : S.lcm id = 390 := by decide +kernel
  have combine := joint_odd_multiples (S:=S) (d:=id) (e:=e) (by simp [S]) positive
  rw [lcm] at combine
  have lowered : (∀ i ∈ S, OddMultiple (id i) e) ↔ OddMultiple 390 e :=
    ⟨fun h => (combine.mp h).2, fun h => combine.mpr ⟨uniform, h⟩⟩
  simpa [S] using lowered

theorem no_common_exponent_for_five_and_seven (e : ℕ) :
    ¬(5 ∣ 1+3^e ∧ 7 ∣ 1+3^e) := by
  have order5 : orderOf ((3 : ℕ) : ZMod (5^1)) = 4 :=
    certify_order (by decide) (by decide +kernel) (by decide +kernel)
  have order7 : orderOf ((3 : ℕ) : ZMod (7^1)) = 6 :=
    certify_order (by decide) (by decide +kernel) (by decide +kernel)
  have half5 : halfOrder 3 5 1 = 2 := by unfold halfOrder; rw [order5]
  have half7 : halfOrder 3 7 1 = 3 := by unfold halfOrder; rw [order7]
  rintro ⟨h5, h7⟩
  have at5 := ((single_supply (q:=3) (p:=5) (k:=1) (e:=e)
    (by decide) (by decide) (by decide)).mp h5).2.2
  have at7 := ((single_supply (q:=3) (p:=7) (k:=1) (e:=e)
    (by decide) (by decide) (by decide)).mp h7).2.2
  rw [half5] at at5
  rw [half7] at at7
  have even : Even e := even_iff_two_dvd.mpr ((odd_multiple_dvd (by decide)).mp at5).1
  obtain ⟨u, hu, rfl⟩ := at7
  exact (Nat.not_even_iff_odd.mpr (Odd.mul (by decide : Odd 3) hu)) even

#print axioms Erdos1052JointSupply.two_prime_powers
#print axioms Erdos1052JointSupply.no_common_exponent_for_five_and_seven

end Erdos1052JointSupply
