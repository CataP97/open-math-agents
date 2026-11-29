import JointOrder
import Mathlib.NumberTheory.Multiplicity

/-! Lift a recipient's order condition from its prime modulus to any requested power. -/

namespace Erdos1052JointSupply

theorem transfer_valuation {p q d u : ℕ} (hp : p.Prime) (oddPrime : p ≠ 2)
    (seed : p ∣ 1+q^d) (odd : Odd u) :
    (1+q^(d*u)).factorization p = (1+q^d).factorization p + u.factorization p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have nondiv : ¬p ∣ q^d := fun h => by
    have sub := Nat.dvd_sub seed h
    have one : p ∣ 1 := by simpa using sub
    exact hp.ne_one (Nat.dvd_one.mp one)
  have lte := padicValNat.pow_add_pow (p:=p) (x:=q^d) (y:=1) (hp.odd_of_ne_two oddPrime)
    (by simpa only [add_comm] using seed) nondiv odd
  simp only [one_pow, ← pow_mul] at lte
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.factorization_def _ hp,
    add_comm 1 (q^(d*u)), add_comm 1 (q^d)]
  exact lte

theorem lift_requirement {p q d e k : ℕ} (hp : p.Prime) (oddPrime : p ≠ 2)
    (positive : 0 < d) (order : orderOf (q : ZMod p) = 2*d) (power : 1 ≤ k) :
    p^k ∣ 1+q^e ↔ OddMultiple (d * p^(k-(1+q^d).factorization p)) e := by
  have base (e : ℕ) : p ∣ 1+q^e ↔ OddMultiple d e := by
    have half : halfOrder q p 1 = d := by
      unfold halfOrder
      rw [pow_one, order]
      omega
    have h := single_supply (q:=q) (p:=p) (k:=1) (e:=e) hp oddPrime le_rfl
    rw [half, pow_one, order] at h
    simpa only [positive, true_and, eq_self_iff_true] using h
  have seed : p ∣ 1+q^d := (base d).mpr ⟨1, by decide, (mul_one _).symm⟩
  let c := (1+q^d).factorization p
  let r := k-c
  constructor
  · intro h
    obtain ⟨u, odd, eq⟩ := (base e).mp ((dvd_pow_self p (by omega : k ≠ 0)).trans h)
    have le := (hp.pow_dvd_iff_le_factorization (by omega : 1+q^e ≠ 0)).mp h
    rw [eq, transfer_valuation hp oddPrime seed odd] at le
    have ur : r ≤ u.factorization p := by
      change k-c ≤ u.factorization p
      change k ≤ c + u.factorization p at le
      omega
    obtain ⟨v, uv⟩ := (hp.pow_dvd_iff_le_factorization odd.pos.ne').mpr ur
    rw [uv] at odd
    exact ⟨v, (Nat.odd_mul.mp odd).2, by rw [eq, uv, mul_assoc]⟩
  · rintro ⟨v, odd, eq⟩
    let u := p^r * v
    have hu : Odd u := (hp.odd_of_ne_two oddPrime).pow.mul odd
    have ur : r ≤ u.factorization p :=
      (hp.pow_dvd_iff_le_factorization hu.pos.ne').mp ⟨v, rfl⟩
    have exponent : e = d*u := by simpa only [u,r,c,mul_assoc] using eq
    apply (hp.pow_dvd_iff_le_factorization (by omega : 1+q^e ≠ 0)).mpr
    rw [exponent, transfer_valuation hp oddPrime seed hu]
    change k ≤ c + u.factorization p
    change k-c ≤ u.factorization p at ur
    omega

theorem height_preserves_binary_valuation {p d r : ℕ} (oddPrime : Odd p) (positive : d ≠ 0) :
    (d * p^r).factorization 2 = d.factorization 2 :=
  ((odd_multiple_valuation positive).mp ⟨p^r, oddPrime.pow, rfl⟩).2.2

#print axioms Erdos1052JointSupply.transfer_valuation
#print axioms Erdos1052JointSupply.lift_requirement
#print axioms Erdos1052JointSupply.height_preserves_binary_valuation

end Erdos1052JointSupply
