import ExponentReduction
import Mathlib.Algebra.Ring.GeomSum

/-! At each odd prime-power step of the exponent, a new odd prime appears. -/

namespace Erdos1052ThreeExponentTowers

open Erdos1052MersenneSources (dvd_pow_add_one_iff)

theorem new_tower_prime {l : ℕ} (hl : l.Prime) (hLarge : 10 < l) (j : ℕ) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ∣ 9^(l^(j+1))+1 ∧ ¬p ∣ 9^(l^j)+1 := by
  let x := 9^(l^j)
  have hOdd := hl.odd_of_ne_two (by omega)
  have hdiv : x+1 ∣ x^l+1 := by
    simpa only [one_pow] using hOdd.nat_add_dvd_pow_add_pow (x := x) (y := 1)
  obtain ⟨q,hq⟩ := hdiv
  have hx9 : 9 ≤ x := by
    have hPow : 1 ≤ l^j := Nat.one_le_pow _ _ hl.pos
    simpa only [x, pow_one] using Nat.pow_le_pow_right (by decide : 0 < (9:ℕ)) hPow
  have hInc : x < x^l := by
    simpa only [pow_one] using pow_lt_pow_right₀ (show 1<x by omega) hl.one_lt
  have hq1 : 1 < q := by
    by_contra! h
    have hLe := Nat.mul_le_mul_left (x+1) h
    rw [←hq, Nat.mul_one] at hLe
    omega
  obtain ⟨p,hp,hpq⟩ := Nat.exists_prime_and_dvd (show q≠1 by omega)
  have hTop : p ∣ x^l+1 := hq ▸ hpq.mul_left (x+1)
  have hx4 : x ≡ 1 [MOD 4] := by
    simpa only [x, one_pow] using (by decide : 9 ≡ 1 [MOD 4]).pow (l^j)
  have hTop4 : x^l+1 ≡ 2 [MOD 4] := by
    simpa only [one_pow] using (hx4.pow l).add_right 1
  have hp₂ : p ≠ 2 := by
    intro he
    subst p
    have hxMod : x%4=1 := hx4
    have hEven : 2 ∣ x+1 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    have hFour : 4 ∣ x^l+1 := hq ▸ Nat.mul_dvd_mul hEven hpq
    rw [Nat.dvd_iff_mod_eq_zero] at hFour
    have hTopMod : (x^l+1)%4=2 := hTop4
    omega
  have hFactL : Fact l.Prime := ⟨hl⟩
  have hFrob (r : ℕ) : (9 : ZMod l)^(l^r) = 9 := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ l r, pow_mul, ih, ZMod.pow_card]
  have hlNo : ¬l ∣ x^l+1 := by
    intro h
    have hxCast : (x : ZMod l) = 9 := by
      simpa only [x, Nat.cast_pow, Nat.cast_ofNat] using hFrob j
    have hMod := (ZMod.natCast_eq_zero_iff (x^l+1) l).mpr h
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, hxCast, ZMod.pow_card] at hMod
    have hTen : l ∣ 10 := (ZMod.natCast_eq_zero_iff 10 l).mp (by norm_num at hMod ⊢; exact hMod)
    exact (Nat.not_le_of_gt hLarge) (Nat.le_of_dvd (by decide) hTen)
  have hPrev : ¬p ∣ x+1 := by
    intro h
    have hpNoX : ¬p ∣ x := fun hx => hp.not_dvd_one ((Nat.dvd_add_right hx).mp h)
    have hpNoL : ¬p ∣ l := by
      intro hL
      rcases (Nat.dvd_prime hl).mp hL with H | H
      · exact hp.ne_one H
      · exact hlNo (H ▸ hTop)
    have : Fact p.Prime := ⟨hp⟩
    have hLTE : (x^l+1).factorization p = (x+1).factorization p + l.factorization p := by
      simpa only [one_pow, Nat.factorization_def _ hp] using
        padicValNat.pow_add_pow (p := p) (x := x) (y := 1) (hp.odd_of_ne_two hp₂) h hpNoX hOdd
    rw [Nat.factorization_eq_zero_of_not_dvd hpNoL, add_zero] at hLTE
    have hProduct := congrArg (fun n : ℕ => n.factorization p) hq
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply] at hProduct
    have hPos : 0 < q.factorization p := hp.factorization_pos_of_dvd (by omega) hpq
    omega
  refine ⟨p,hp,hp.two_le.lt_of_ne (Ne.symm hp₂),?_,hPrev⟩
  simpa only [pow_succ l j, pow_mul, x] using hTop

theorem order_four_of_sq {p : ℕ} [Fact p.Prime] [Fact (2 < p)] {z : ZMod p}
    (hSq : z^2 = -1) : orderOf z = 4 := by
  have hFourth : z^4 = 1 := by
    rw [show (4:ℕ)=2*2 by decide, pow_mul, hSq]
    norm_num
  have hDvd := orderOf_dvd_of_pow_eq_one hFourth
  have hNone : ¬ orderOf z ∣ 2 := fun h =>
    ZMod.neg_one_ne_one (hSq.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 2) (i := orderOf z)).mp hDvd
  have hk2 : k = 2 := by
    by_contra hkNe
    apply hNone
    rw [he]
    simpa only [pow_one] using pow_dvd_pow 2 (show k≤1 by omega)
  rw [he,hk2]
  decide

/-- The new prime at level j+1 has exact multiplicative order 4*l^(j+1). -/
theorem tower_order {p l : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hl : l.Prime) (hl2 : l ≠ 2) (j : ℕ)
    (hTop : p ∣ 9^(l^(j+1))+1) (hPrev : ¬p ∣ 9^(l^j)+1) :
    orderOf (3 : ZMod p) = 4*l^(j+1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨hp2⟩
  let a : ZMod p := 3
  have hNine : (9 : ZMod p) = a^2 := by norm_num [a]
  have hTopA : a^(2*l^(j+1)) = -1 := by
    simpa only [Nat.cast_ofNat, hNine, ← pow_mul] using dvd_pow_add_one_iff.mp hTop
  have hNotPrev : a^(2*l^j) ≠ -1 := by
    intro h
    exact hPrev (dvd_pow_add_one_iff.mpr (by simpa only [Nat.cast_ofNat,hNine,← pow_mul] using h))
  have hUpper : a^(4*l^(j+1)) = 1 := by
    rw [show 4*l^(j+1)=(2*l^(j+1))*2 by ring,pow_mul,hTopA]
    norm_num
  let z := a^(l^(j+1))
  have hz : z^2 = -1 := by
    dsimp [z]
    rw [←pow_mul, Nat.mul_comm]
    exact hTopA
  have hOrder4 : 4 ∣ orderOf a := by
    have h := orderOf_pow_dvd (x := a) (l^(j+1))
    change orderOf z ∣ orderOf a at h
    rwa [order_four_of_sq hz] at h
  let y := a^4
  have hy : y^(l^(j+1)) = 1 := by simpa only [y,← pow_mul] using hUpper
  have hyPrev : ¬orderOf y ∣ l^j := by
    intro h
    have hOne := orderOf_dvd_iff_pow_eq_one.mp h
    have hSq : (a^(2*l^j))^2 = (1 : ZMod p)^2 := by
      rw [one_pow, ←pow_mul, show (2*l^j)*2=4*l^j by ring]
      simpa only [y,← pow_mul] using hOne
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hSq with hUnit | hBad
    · have hRaise := congrArg (fun x : ZMod p => x^l) hUnit
      change (a^(2*l^j))^l=(1 : ZMod p)^l at hRaise
      rw [←pow_mul, Nat.mul_assoc, ←pow_succ, hTopA, one_pow] at hRaise
      exact ZMod.neg_one_ne_one hRaise
    · exact hNotPrev hBad
  obtain ⟨s, hs, he⟩ := (Nat.dvd_prime_pow hl).mp (orderOf_dvd_of_pow_eq_one hy)
  have hsEq : s=j+1 := by
    by_contra hsNe
    apply hyPrev
    rw [he]
    exact pow_dvd_pow _ (by omega)
  have hOrderL : l^(j+1) ∣ orderOf a := by
    have h := orderOf_pow_dvd (x := a) 4
    change orderOf y ∣ orderOf a at h
    rwa [he, hsEq] at h
  have hC : Nat.Coprime 4 (l^(j+1)) := by
    have hc := (Nat.coprime_primes Nat.prime_two hl).mpr hl2.symm
    simpa using hc.pow 2 (j+1)
  exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hUpper)
    (hC.mul_dvd_of_dvd_of_dvd hOrder4 hOrderL)

theorem forced_tower_label {l : ℕ} (hl : l.Prime) (hLarge : 10 < l) (j : ℕ) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≠ 5 ∧ p ∣ 9^(l^(j+1))+1 ∧
      orderOf (3 : ZMod p) = 4*l^(j+1) := by
  obtain ⟨p,hp,hp2,hTop,hPrev⟩ := new_tower_prime hl hLarge j
  have h5 : p ≠ 5 := by
    intro he
    subst p
    have hOdd : Odd (l^j) := (hl.odd_of_ne_two (by omega : l≠2)).pow
    have hTen : 10 ∣ 9^(l^j)+1 := by
      simpa only [one_pow] using hOdd.nat_add_dvd_pow_add_pow (x := 9) (y := 1)
    exact hPrev ((by decide : 5 ∣ 10).trans hTen)
  exact ⟨p,hp,hp2,h5,hTop,tower_order hp hp2 hl (by omega) j hTop hPrev⟩

#print axioms new_tower_prime
#print axioms tower_order
#print axioms forced_tower_label

end Erdos1052ThreeExponentTowers
