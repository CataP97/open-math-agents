import Mathlib

/-! A squarefree successor cannot share an odd prime with its exponent. -/

namespace Erdos1052SquarefreeOrders

theorem odd_prime_not_dvd_exponent {b e p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hs : Squarefree (b^e+1)) (hd : p ∣ b^e+1) : ¬p ∣ e := by
  intro he
  obtain ⟨j,hj⟩ := he
  let x := b^j
  have heq : b^e = x^p := by rw [hj,Nat.mul_comm p j,pow_mul]
  rw [heq] at hd hs
  let : Fact p.Prime := ⟨hp⟩
  have hxmod : x^p ≡ x [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    exact ZMod.pow_card (x : ZMod p)
  have hxp : p ∣ x+1 := Nat.modEq_zero_iff_dvd.mp
    ((hxmod.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  have nox : ¬ p ∣ x := by
    intro h
    have hd : p ∣ 1+x := by rwa [Nat.add_comm]
    exact hp.not_dvd_one ((Nat.dvd_add_left h).mp hd)
  have hodd := hp.odd_of_ne_two hp2
  have hLTE : emultiplicity p (x^p+1) = emultiplicity p (x+1) + emultiplicity p p := by
    have h := Nat.emultiplicity_pow_add_pow hp hodd hxp nox hodd
    simpa only [one_pow] using h
  have h1 : (1 : ℕ) ≤ emultiplicity p (x+1) :=
    le_emultiplicity_of_pow_dvd (by simpa only [pow_one] using hxp)
  have h2 : (1 : ℕ) ≤ emultiplicity p p :=
    le_emultiplicity_of_pow_dvd (by simp only [pow_one, dvd_refl])
  have hboth : (2 : ℕ) ≤ emultiplicity p (x^p+1) := by
    rw [hLTE]
    simpa only [← Nat.cast_add] using add_le_add h1 h2
  have hsquare : p*p ∣ x^p+1 := by
    rw [←pow_two]
    exact pow_dvd_of_le_emultiplicity hboth
  exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp) hsquare

theorem normalized_coprime {b e : ℕ} (hb : b%4=1) (hs : Squarefree (b^e+1)) :
    Nat.Coprime e ((b^e+1)/2) := by
  have hm : b ≡ 1 [MOD 4] := hb
  have hx : (b^e+1)%4=2 := by
    have h : (b^e+1)%4 = (1^e+1)%4 := (hm.pow e).add_right 1
    rw [one_pow,show ((1+1:ℕ)%4)=2 by decide] at h
    exact h
  have h2 : 2 ∣ b^e+1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hdivide : (b^e+1)/2 ∣ b^e+1 := ⟨2, (Nat.div_mul_cancel h2).symm⟩
  apply Nat.coprime_of_dvd
  intro p hp he hd
  have hp2 : p ≠ 2 := by
    intro heq
    subst p
    have hmod := Nat.mod_eq_zero_of_dvd hd
    omega
  exact odd_prime_not_dvd_exponent hp hp2 hs (hd.trans hdivide) he

#print axioms odd_prime_not_dvd_exponent
#print axioms normalized_coprime

end Erdos1052SquarefreeOrders
