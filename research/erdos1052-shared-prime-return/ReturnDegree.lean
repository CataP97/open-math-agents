import UPNLedger

/-! Constraints from a single prime in the first odd successor. -/

namespace Erdos1052SharedPrimeReturn

open private two_pow_dvd odd_square_mod_four from ReturnPower

private theorem odd_quotient {x m : ℕ} (hx : Odd x) (hm : Odd m) :
    ∃ H : ℕ, Odd H ∧ x^m+1=(x+1)*H := by
  obtain ⟨H,hH⟩ := (show x+1 ∣ x^m+1 by simpa only [one_pow] using hm.nat_add_dvd_pow_add_pow x 1)
  have hx1 : 1 ≤ x^2 := Nat.one_le_of_lt (pow_pos hx.pos _)
  have hEven : 2 ∣ x-1 := by obtain ⟨j,hj⟩ := hx; exact ⟨j,by omega⟩
  have hd : (x+1)*2 ∣ x^2-1 := by
    have hsq : x^2-1=(x+1)*(x-1) := by
      simpa only [one_pow] using Nat.pow_two_sub_pow_two x 1
    rw [hsq]
    exact Nat.mul_dvd_mul (dvd_refl _) hEven
  have hs := ((Nat.modEq_iff_dvd' hx1).mpr hd).symm
  obtain ⟨k,hk⟩ := hm
  have hm' : m = 2*k+1 := by omega
  have hpow : x^m ≡ x [MOD (x+1)*2] := by
    rw [hm',pow_succ,pow_mul]
    simpa only [one_pow,one_mul] using (hs.pow k).mul_right x
  have hprod : (x+1)*H ≡ (x+1)*1 [MOD (x+1)*2] := by
    simpa only [hH,mul_one] using hpow.add_right 1
  exact ⟨H,Nat.odd_iff.mpr (hprod.mul_left_cancel' (Nat.succ_ne_zero _)),hH⟩

/-- A shared seed prime greater than 3 with a single simple first successor
has a power-of-two exponent. Its first edge has binary valuation one. -/
theorem exponent_of_simple_first_successor {p a d e q : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (seed : p ∣ 2^a+1)
    (hd : 2 ≤ d) (he : 0 < e) (hq : q.Prime) (first : p^d+1=2^e*q) :
    ∃ k : ℕ, 0 < k ∧ d=2^k ∧ e=1 := by
  obtain ⟨k,m,hm,hkm⟩ := Nat.exists_eq_two_pow_mul_odd (show d ≠ 0 by omega)
  let y := p^(2^k)
  have hY : 1 < y := Nat.one_lt_pow (Nat.two_pow_pos _).ne' hp.one_lt
  have hy := (hp.odd_of_ne_two hp2).pow (n := 2^k)
  obtain ⟨H,hodd,hH⟩ := odd_quotient (x:=y) hy hm
  have hprod : (y+1)*H = 2^e*q := calc
    _ = y^m+1 := hH.symm
    _ = p^d+1 := by simp only [y,←pow_mul,←hkm]
    _ = _ := first
  have hm1 : m = 1 := by
    by_contra! hnot
    have hm2 : 1 < m := by have := hm.pos; omega
    have hYlt : y < y^m := by
      simpa only [pow_one] using (Nat.pow_lt_pow_right hY hm2)
    have hH1 : H ≠ 1 := by
      rintro rfl
      simp only [mul_one] at hH
      omega
    have hdiv : H ∣ 2^e*q := hprod ▸ dvd_mul_left H (y+1)
    have hcop : H.Coprime (2^e) := hodd.coprime_two_left.symm.pow_right _
    have hHq : H = q := (hq.eq_one_or_self_of_dvd H (hcop.dvd_of_dvd_mul_left hdiv)).resolve_left hH1
    rw [hHq] at hprod
    have hbin : y+1 = 2^e := Nat.mul_right_cancel hq.pos hprod
    cases k with
    | zero =>
      exact hp3 (seed_of_binary_predecessor hp hp2 seed (by simpa only [y,pow_zero,pow_one] using hbin))
    | succ k =>
      have hySq : y = (p^(2^k))^2 := by simp only [y,pow_succ,pow_mul]
      have hmod := odd_square_mod_four (z:=p^(2^k)) ((hp.odd_of_ne_two hp2).pow)
      rw [←hySq] at hmod
      have he1 : e = 1 := by
        by_contra! he1
        have hfour : 4 ∣ 2^e := by
          simpa only [show (2:ℕ)^2=4 by decide] using (two_pow_dvd (show 2 ≤ e by omega))
        rw [←hbin,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,hmod] at hfour
        norm_num at hfour
      rw [he1] at hbin
      norm_num at hbin
      omega
  have hpow : d = 2^k := by simpa only [hm1,mul_one] using hkm
  have hk : 0 < k := by
    by_contra! bad
    have hz : k = 0 := by omega
    simp only [hz,pow_zero] at hpow
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hsq : p^d=(p^(2^j))^2 := by simp only [hpow,Nat.pow_succ,pow_mul]
  have hmod := odd_square_mod_four (z:=p^(2^j)) ((hp.odd_of_ne_two hp2).pow)
  refine ⟨j+1,by omega,hpow,?_⟩
  by_contra! he1
  have hfour : 4 ∣ 2^e := by
    simpa only [show (2:ℕ)^2=4 by decide] using (two_pow_dvd (show 2 ≤ e by omega))
  have hdvd : 4 ∣ p^d+1 := first ▸ hfour.mul_right q
  rw [hsq,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,hmod] at hdvd
  norm_num at hdvd

/-- A closed unary chain with an initial simple successor and shared prime
above 3 requires at least half of its full valuation from other donors. -/
theorem pure_start_budget {n p q f length : ℕ} {x edge : ℕ → ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (seed : p ∣ 2^n.factorization 2+1) (seedOnce : ¬ p^2 ∣ 2^n.factorization 2+1)
    (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (simple : n.factorization q = 1)
    (hf : 0 < f) (hL : 2 ≤ length) (first : x 0 = p^n.factorization p)
    (headPrime : (x 1).Prime) (tail : x (length-1) = q) (last : x length = p^f)
    (positive : ∀ i < length, 0 < edge i)
    (steps : ∀ i < length, x i + 1 = 2^edge i * x (i+1)) :
    (∃ k : ℕ, 2 ≤ k ∧ n.factorization p = 2^k) ∧ edge 0 = 1 ∧
      n.factorization p ≤ 2*otherIntake n p q := by
  obtain ⟨hbound,_,hstrong⟩ := returning_supplier hn hp hp2 seed seedOnce hq hq2 simple
    hf hL first tail last positive steps
  have hstart := steps 0 (by omega)
  rw [first,Nat.zero_add] at hstart
  obtain ⟨k,hk,hpow,he⟩ := exponent_of_simple_first_successor
    hp hp2 hp3 seed (by omega) (positive 0 (by omega)) headPrime hstart
  have hd2 : 2 ≤ k := by
    by_contra! bad
    have hk1 : k = 1 := by omega
    simp only [hk1,pow_one] at hpow
    have hf1 : f = 1 := by omega
    have hreturn := steps (length-1) (by omega)
    rw [show (length-1+1)=length by omega,tail,last] at hreturn
    have ledger := source_ledger hn hp hp2 seed seedOnce hq hq2 simple hreturn
    have hother := (hstrong hp3).1
    omega
  have hEven : Even (n.factorization p) := by
    rw [hpow]
    exact (by decide : Even (2:ℕ)).pow_of_ne_zero hk.ne'
  obtain ⟨b,hb⟩ := hEven
  have hother := (hstrong hp3).1
  exact ⟨⟨k,hd2,hpow⟩,he,by omega⟩

#print axioms exponent_of_simple_first_successor
#print axioms pure_start_budget

end Erdos1052SharedPrimeReturn
