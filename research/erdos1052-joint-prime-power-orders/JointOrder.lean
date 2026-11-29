import PrimePowerOrder
import Mathlib.Algebra.GCDMonoid.FinsetLemmas

/-! A finite family of supplied prime powers gives one least common multiple and a parity test. -/

namespace Erdos1052JointSupply

open Finset

def OddMultiple (d e : ℕ) : Prop := ∃ u : ℕ, Odd u ∧ e = d*u

theorem odd_multiple_dvd {d e : ℕ} (hd : 0 < d) :
    OddMultiple d e ↔ d ∣ e ∧ ¬2*d ∣ e := by
  rw [mul_comm 2 d]
  constructor
  · rintro ⟨u, odd, rfl⟩
    refine ⟨⟨u, rfl⟩, fun h => ?_⟩
    exact Nat.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr ((Nat.mul_dvd_mul_iff_left hd).mp h))
  · rintro ⟨⟨u, rfl⟩, h⟩
    exact ⟨u, Nat.not_even_iff_odd.mp (fun ev => h ((Nat.mul_dvd_mul_iff_left hd).mpr ev.two_dvd)), rfl⟩

theorem odd_multiple_valuation {d e : ℕ} (hd : d ≠ 0) :
    OddMultiple d e ↔ e ≠ 0 ∧ d ∣ e ∧ e.factorization 2 = d.factorization 2 := by
  constructor
  · rintro ⟨u, odd, rfl⟩
    have hu : u ≠ 0 := by rintro rfl; simp at odd
    have nondiv : ¬2 ∣ u := fun h => Nat.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr h)
    refine ⟨mul_ne_zero hd hu, ⟨u, rfl⟩, ?_⟩
    rw [Nat.factorization_mul hd hu, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd nondiv, add_zero]
  · rintro ⟨he, ⟨u, rfl⟩, equal⟩
    have hu : u ≠ 0 := fun h => he (by simp [h])
    rw [Nat.factorization_mul hd hu, Finsupp.add_apply] at equal
    refine ⟨u, Nat.not_even_iff_odd.mp (fun even => ?_), rfl⟩
    have div : (2:ℕ)^1 ∣ u := by simpa only [pow_one] using even.two_dvd
    have one := (Nat.prime_two.pow_dvd_iff_le_factorization hu).mp div
    omega

theorem joint_odd_multiples {ι : Type*} {S : Finset ι} {d : ι → ℕ} {e : ℕ}
    (ne : S.Nonempty) (positive : ∀ i ∈ S, 0 < d i) :
    (∀ i ∈ S, OddMultiple (d i) e) ↔
      (∀ i ∈ S, ∀ j ∈ S, (d i).factorization 2 = (d j).factorization 2) ∧
        OddMultiple (S.lcm d) e := by
  have nz : ∀ i ∈ S, d i ≠ 0 := fun i hi => (positive i hi).ne'
  have lcm_nz : S.lcm d ≠ 0 := Finset.lcm_ne_zero_iff.mpr nz
  have common (uniform : ∀ i ∈ S, ∀ j ∈ S, (d i).factorization 2 = (d j).factorization 2)
      (i : ι) (hi : i ∈ S) :
      (S.lcm d).factorization 2 = (d i).factorization 2 := by
    rw [Finset.factorization_lcm nz]
    exact le_antisymm (Finset.sup_le fun j hj => (uniform j hj i hi).le)
      (Finset.le_sup (f := fun j => (d j).factorization 2) hi)
  constructor
  · intro h
    have data (i : ι) (hi : i ∈ S) := (odd_multiple_valuation (nz i hi)).mp (h i hi)
    have uniform (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) :=
      (data i hi).2.2.symm.trans (data j hj).2.2
    obtain ⟨i, hi⟩ := ne
    exact ⟨uniform, (odd_multiple_valuation lcm_nz).mpr
      ⟨(data i hi).1, Finset.lcm_dvd (fun j hj => (data j hj).2.1),
        (data i hi).2.2.trans (common uniform i hi).symm⟩⟩
  · rintro ⟨uniform, h⟩ i hi
    obtain ⟨he, div, val⟩ := (odd_multiple_valuation lcm_nz).mp h
    exact (odd_multiple_valuation (nz i hi)).mpr
      ⟨he, (Finset.dvd_lcm hi).trans div, val.trans (common uniform i hi)⟩

theorem order_to_half {o e : ℕ} :
    (o ≠ 0 ∧ o ∣ 2*e ∧ ¬o ∣ e) ↔
      ∃ d : ℕ, 0 < d ∧ o = 2*d ∧ OddMultiple d e := by
  constructor
  · rintro ⟨nonzero, twice, once⟩
    have even : Even o := by
      by_contra h
      exact once ((Nat.not_even_iff_odd.mp h).coprime_two_right.dvd_of_dvd_mul_left twice)
    obtain ⟨d, hd⟩ := even
    have order : o = 2*d := by omega
    have positive : 0 < d := by omega
    rw [order] at twice once
    exact ⟨d, positive, order, (odd_multiple_dvd positive).mpr
      ⟨(Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp twice, once⟩⟩
  · rintro ⟨d, hd, rfl, h⟩
    obtain ⟨div, nondiv⟩ := (odd_multiple_dvd hd).mp h
    exact ⟨by omega, (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mpr div, nondiv⟩

noncomputable def halfOrder (q p k : ℕ) : ℕ :=
  orderOf (q : ZMod (p^k)) / 2

theorem single_supply {q p k e : ℕ} (hp : p.Prime) (odd : p ≠ 2) (hk : 1 ≤ k) :
    p^k ∣ 1+q^e ↔
      0 < halfOrder q p k ∧
      orderOf (q : ZMod (p^k)) = 2 * halfOrder q p k ∧ OddMultiple (halfOrder q p k) e := by
  rw [prime_power_order hp odd hk, order_to_half]
  constructor
  · rintro ⟨d, hd, equality, odd_mult⟩
    have half : halfOrder q p k = d := by
      unfold halfOrder
      omega
    simpa only [half] using And.intro hd (And.intro equality odd_mult)
  · rintro ⟨positive, equality, h⟩
    exact ⟨halfOrder q p k, positive, equality, h⟩

theorem joint_supply {ι : Type*} {S : Finset ι} {p k : ι → ℕ} {q e : ℕ}
    (nonempty : S.Nonempty) (prime : ∀ i ∈ S, (p i).Prime)
    (odd : ∀ i ∈ S, p i ≠ 2) (power : ∀ i ∈ S, 1 ≤ k i) :
    let d i := halfOrder q (p i) (k i)
    (∀ i ∈ S, (p i)^(k i) ∣ 1+q^e) ↔
      (∀ i ∈ S, 0 < d i ∧ orderOf (q : ZMod ((p i)^(k i))) = 2*d i) ∧
      (∀ i ∈ S, ∀ j ∈ S, (d i).factorization 2 = (d j).factorization 2) ∧
      OddMultiple (S.lcm d) e := by
  intro d
  constructor
  · intro h
    have data (i : ι) (hi : i ∈ S) :=
      (single_supply (prime i hi) (odd i hi) (power i hi)).mp (h i hi)
    refine ⟨fun i hi => ⟨(data i hi).1, (data i hi).2.1⟩, ?_⟩
    exact (joint_odd_multiples nonempty (fun i hi => (data i hi).1)).mp
      (fun i hi => (data i hi).2.2)
  · rintro ⟨orders, residue⟩ i hi
    have common := (joint_odd_multiples nonempty (fun j hj => (orders j hj).1)).mpr residue
    exact (single_supply (prime i hi) (odd i hi) (power i hi)).mpr
      ⟨(orders i hi).1, (orders i hi).2, common i hi⟩

theorem least_joint_exponent {ι : Type*} {S : Finset ι} {p k : ι → ℕ} {q : ℕ}
    (nonempty : S.Nonempty) (prime : ∀ i ∈ S, (p i).Prime)
    (odd : ∀ i ∈ S, p i ≠ 2) (power : ∀ i ∈ S, 1 ≤ k i) :
    let d i := halfOrder q (p i) (k i)
    (∀ i ∈ S, 0 < d i ∧ orderOf (q : ZMod ((p i)^(k i))) = 2*d i) →
    (∀ i ∈ S, ∀ j ∈ S, (d i).factorization 2 = (d j).factorization 2) →
    IsLeast {e : ℕ | ∀ i ∈ S, (p i)^(k i) ∣ 1+q^e} (S.lcm d) := by
  intro d orders uniform
  have lcm_nz : S.lcm d ≠ 0 :=
    Finset.lcm_ne_zero_iff.mpr (fun i hi => (orders i hi).1.ne')
  constructor
  · exact (joint_supply nonempty prime odd power).mpr
      ⟨orders, uniform, ⟨1, by decide, (mul_one _).symm⟩⟩
  · intro e member
    have multiple := ((joint_supply nonempty prime odd power).mp member).2.2
    have data := (odd_multiple_valuation lcm_nz).mp multiple
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero data.1) data.2.1

#print axioms Erdos1052JointSupply.odd_multiple_dvd
#print axioms Erdos1052JointSupply.odd_multiple_valuation
#print axioms Erdos1052JointSupply.joint_odd_multiples
#print axioms Erdos1052JointSupply.order_to_half
#print axioms Erdos1052JointSupply.single_supply
#print axioms Erdos1052JointSupply.joint_supply
#print axioms Erdos1052JointSupply.least_joint_exponent

end Erdos1052JointSupply
