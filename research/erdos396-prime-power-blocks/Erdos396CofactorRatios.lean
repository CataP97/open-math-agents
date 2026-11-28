import Erdos396PrimePowerBlocks
import Mathlib.Tactic.IntervalCases

/-! Joint carry tests for two large primes in a window factor of Erdős #396. -/

namespace Erdos396CofactorRatios

open Finset
open Erdos396PrimePowerBlocks (prime_power_cofactor_test)

private theorem prime_dvd_in_one_digit_range {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hSize : 2*m < p^2) : p ∣ m.centralBinom ↔ p ≤ 2*(m%p) := by
  have hLog := (Nat.log_lt_iff_lt_pow hp.one_lt (by omega : m+m ≠ 0)).mpr
    (by omega : m+m < p^2)
  rw [hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero _),
    Nat.centralBinom_eq_two_mul_choose, two_mul m, Nat.factorization_choose' hp hLog,
    show Ico (1 : ℕ) 2 = {1} by decide, filter_singleton]
  simp only [pow_one, ← two_mul]
  split_ifs with h
  · simp [h]
  · simp [h]

private theorem prime_cofactor {p m i : ℕ} (hp : p.Prime) (hOffset : 2*i < p) :
    p ∣ (p*m+i).centralBinom ↔ p ∣ m.centralBinom := by
  simpa only [pow_one] using prime_power_cofactor_test (m := m) (e := 1) hp (by decide) hOffset

/-- For p < q and p large relative to the fixed cofactor m, the two
large-prime requirements in the term m*p*q are exactly two carry tests
on the cofactors m*q and m*p. -/
theorem joint_carry_of_fixed_cofactor {m p q i : ℕ} (hm : 0 < m) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hpSize : 4*m^2 < p) (hi : 2*i < p) :
    (p ∣ (m*p*q+i).centralBinom ∧ q ∣ (m*p*q+i).centralBinom) ↔
      (p ≤ 2*((m*q)%p) ∧ q ≤ 2*((m*p)%q)) := by
  have hPshift : p ∣ (m*p*q+i).centralBinom ↔ p ∣ (m*q).centralBinom := by
    rw [show m*p*q+i = p*(m*q)+i by ring]
    exact prime_cofactor hp hi
  have hQshift : q ∣ (m*p*q+i).centralBinom ↔ q ∣ (m*p).centralBinom := by
    rw [show m*p*q+i = q*(m*p)+i by ring]
    exact prime_cofactor hq (hi.trans hpq)
  have hmq : 2*m < q := by
    have hmul := Nat.mul_le_mul_left m (show 1 ≤ m by omega)
    nlinarith only [hm,hmul,hpq,hpSize]
  have hQsmall : 2*(m*p) < q^2 := by
    calc
      2*(m*p) = (2*m)*p := by ring
      _ ≤ (2*m)*q := Nat.mul_le_mul_left _ hpq.le
      _ < q*q := Nat.mul_lt_mul_of_pos_right hmq hq.pos
      _ = q^2 := by ring
  have hQcarry := prime_dvd_in_one_digit_range hq (Nat.mul_pos hm hp.pos) hQsmall
  rw [hPshift,hQshift,hQcarry]
  have hPsmall (hqCarry : q ≤ 2*((m*p)%q)) : 2*(m*q) < p^2 := by
    have hqBound : q ≤ 2*(m*p) :=
      hqCarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))
    calc
      2*(m*q) = (2*m)*q := by ring
      _ ≤ (2*m)*(2*(m*p)) := Nat.mul_le_mul_left _ hqBound
      _ = (4*m^2)*p := by ring
      _ < p*p := Nat.mul_lt_mul_of_pos_right hpSize hp.pos
      _ = p^2 := by ring
  exact ⟨fun ⟨hP,hQ⟩ => ⟨(prime_dvd_in_one_digit_range hp (Nat.mul_pos hm hq.pos)
      (hPsmall hQ)).mp hP,hQ⟩,
    fun ⟨hP,hQ⟩ => ⟨(prime_dvd_in_one_digit_range hp (Nat.mul_pos hm hq.pos)
      (hPsmall hQ)).mpr hP,hQ⟩⟩

private theorem doubled_quotient_decomposition (x p : ℕ) :
    2*x = (2*(x/p))*p + 2*(x%p) := by
  calc
    2*x = 2*(p*(x/p)+x%p) := by rw [Nat.div_add_mod]
    _ = _ := by ring

private theorem quotient_in_carry_band {x p : ℕ} (hp : 0 < p) (hCarry : p ≤ 2*(x%p)) :
    (2*(x/p)+1)*p ≤ 2*x ∧ 2*x < (2*(x/p)+2)*p := by
  have hRem := Nat.mod_lt x hp
  rw [doubled_quotient_decomposition x p,add_mul,add_mul,one_mul]
  omega

private theorem carry_band {x p : ℕ} (hp : 0 < p) :
    p ≤ 2*(x%p) ↔ ∃ j : ℕ, (2*j+1)*p ≤ 2*x ∧ 2*x < (2*j+2)*p := by
  constructor
  · intro h
    exact ⟨x/p,quotient_in_carry_band hp h⟩
  · rintro ⟨j,hL,hR⟩
    have hL' : 2*(j*p)+p ≤ 2*x := by
      convert hL using 1
      ring
    have hR' : 2*x < 2*((j+1)*p) := by
      convert hR using 1
      ring
    have hjL := (Nat.le_div_iff_mul_le hp).mpr (show j*p ≤ x by omega)
    have hjU := (Nat.div_lt_iff_lt_mul hp).mpr (show x < (j+1)*p by omega)
    have hj : j = x/p := by omega
    subst j
    rw [doubled_quotient_decomposition x p,show 2*(x/p*p) = (2*(x/p))*p by ring] at hL'
    omega

/-- The two carry tests become an intersection of two rational bands
for q/p, written without division using their two integer indices. -/
theorem joint_rational_bands {m p q i : ℕ} (hm : 0 < m) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hpSize : 4*m^2 < p) (hi : 2*i < p) :
    p*q ∣ (m*p*q+i).centralBinom ↔
      ∃ j k : ℕ, m ≤ j ∧ j < 2*m^2 ∧ k < m ∧
        (2*j+1)*p ≤ 2*(m*q) ∧ 2*(m*q) < (2*j+2)*p ∧
        (2*k+1)*q ≤ 2*(m*p) ∧ 2*(m*p) < (2*k+2)*q := by
  have hCoprime : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq.ne
  constructor
  · intro h
    have hBoth : p ∣ (m*p*q+i).centralBinom ∧ q ∣ (m*p*q+i).centralBinom :=
      ⟨(dvd_mul_right p q).trans h,(dvd_mul_left q p).trans h⟩
    obtain ⟨hP,hQ⟩ := (joint_carry_of_fixed_cofactor hm hp hq hpq hpSize hi).mp hBoth
    have hBound : q ≤ 2*(m*p) := hQ.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))
    have hNe : q ≠ 2*(m*p) := by
      intro he
      have hd : p ∣ q := he.symm ▸ dvd_mul_of_dvd_right (dvd_mul_left p m) 2
      exact hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
    have hQbound := lt_of_le_of_ne hBound hNe
    have hjlo : m ≤ (m*q)/p := (Nat.le_div_iff_mul_le hp.pos).mpr
      (Nat.mul_le_mul_left _ hpq.le)
    have hjhi : (m*q)/p < 2*m^2 := by
      apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
      calc
        m*q < m*(2*(m*p)) := Nat.mul_lt_mul_of_pos_left hQbound hm
        _ = (2*m^2)*p := by ring
    have hkhi : (m*p)/q < m := (Nat.div_lt_iff_lt_mul hq.pos).mpr
      (Nat.mul_lt_mul_of_pos_left hpq hm)
    exact ⟨(m*q)/p,(m*p)/q,hjlo,hjhi,hkhi,
      (quotient_in_carry_band hp.pos hP).1,(quotient_in_carry_band hp.pos hP).2,
      (quotient_in_carry_band hq.pos hQ).1,(quotient_in_carry_band hq.pos hQ).2⟩
  · rintro ⟨j,k,_,_,_,hJ₁,hJ₂,hK₁,hK₂⟩
    have hP := (carry_band hp.pos).mpr ⟨j,hJ₁,hJ₂⟩
    have hQ := (carry_band hq.pos).mpr ⟨k,hK₁,hK₂⟩
    obtain ⟨hIp,hIq⟩ := (joint_carry_of_fixed_cofactor hm hp hq hpq hpSize hi).mpr ⟨hP,hQ⟩
    exact hCoprime.mul_dvd_of_dvd_of_dvd hIp hIq

#print axioms joint_carry_of_fixed_cofactor
#print axioms joint_rational_bands


/-- The balanced semiprime interval used in Pomerance's argument is also
necessary for this local test when the offset is smaller than p/2. -/
theorem semiprime_iff {p q i : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hpSize : 4 < p) (hi : 2*i < p) :
    p*q ∣ (p*q+i).centralBinom ↔ 3*p ≤ 2*q ∧ q < 2*p := by
  have h := joint_rational_bands (m := 1) (i := i) (by decide) hp hq hpq
    (by simpa only [one_pow,mul_one] using hpSize) hi
  simp only [one_mul,one_pow,mul_one] at h
  rw [h]
  constructor
  · rintro ⟨j,k,hjlo,hjhi,hkhi,hL,hU,_,_⟩
    obtain rfl : j = 1 := by omega
    obtain rfl : k = 0 := by omega
    omega
  · rintro ⟨hL,hU⟩
    refine ⟨1,0,by decide,by decide,by decide,?_,?_,?_,?_⟩ <;> omega

/-- The first nontrivial fixed cofactor has exactly five joint carry
intervals, with conditions expressed as inequalities between integers. -/
theorem twice_semiprime_iff {p q i : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hpSize : 16 < p) (hi : 2*i < p) :
    p*q ∣ (2*p*q+i).centralBinom ↔
      (5*p ≤ 4*q ∧ 3*q ≤ 4*p) ∨
      (9*p ≤ 4*q ∧ 2*q < 5*p) ∨
      (11*p ≤ 4*q ∧ q < 3*p) ∨
      (13*p ≤ 4*q ∧ 2*q < 7*p) ∨
      (15*p ≤ 4*q ∧ q < 4*p) := by
  rw [joint_rational_bands (m := 2) (by decide) hp hq hpq
    (by simpa only [show 4*2^2=16 by decide] using hpSize) hi]
  constructor
  · rintro ⟨j,k,hjlo,hjhi,hkhi,hJ₁,hJ₂,hK₁,hK₂⟩
    norm_num at hjhi
    interval_cases k <;> interval_cases j <;> omega
  · rintro (h | h | h | h | h)
    · exact ⟨2,1,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩
    · exact ⟨4,0,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩
    · exact ⟨5,0,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩
    · exact ⟨6,0,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩
    · exact ⟨7,0,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩

/-- Every fixed cofactor has a nonempty joint carry interval near the
top endpoint 2*m of the ratio q/p. -/
theorem top_ratio_band_suffices {m p q i : ℕ} (hm : 0 < m) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hpSize : 4*m^2 < p) (hi : 2*i < p)
    (hL : (4*m^2-1)*p ≤ 2*(m*q)) (hU : q < 2*(m*p)) :
    p*q ∣ (m*p*q+i).centralBinom := by
  have hMm : m ≤ m^2 := by
    simpa only [pow_two,mul_one] using Nat.mul_le_mul_left m (show 1 ≤ m by omega)
  have hMpos : 0 < m^2 := pow_pos hm _
  have hMid : m*p < q := by
    by_contra! hc
    have hContr := Nat.mul_lt_mul_of_pos_right (show 2*m^2 < 4*m^2-1 by omega) hp.pos
    have hMul : 2*(m*q) ≤ (2*m^2)*p := by
      calc
        2*(m*q) = (2*m)*q := by ring
        _ ≤ (2*m)*(m*p) := Nat.mul_le_mul_left _ hc
        _ = _ := by ring
    exact (not_le_of_gt hContr) (hL.trans hMul)
  have hCap : 2*(m*q) < (4*m^2)*p := by
    calc
      2*(m*q) = (2*m)*q := by ring
      _ < (2*m)*(2*(m*p)) := Nat.mul_lt_mul_of_pos_left hU (by positivity)
      _ = _ := by ring
  refine (joint_rational_bands hm hp hq hpq hpSize hi).mpr
    ⟨2*m^2-1,0,by omega,by omega,hm,?_,?_,?_,?_⟩
  · rwa [show 2*(2*m^2-1)+1 = 4*m^2-1 by omega]
  · rwa [show 2*(2*m^2-1)+2 = 4*m^2 by omega]
  · simpa only [mul_zero,zero_add,one_mul] using hU.le
  · simpa only [mul_zero,zero_add] using Nat.mul_lt_mul_of_pos_left hMid (by decide : 0 < 2)

#print axioms semiprime_iff
#print axioms twice_semiprime_iff
#print axioms top_ratio_band_suffices


/-- Once the cofactor is supplied, its divisibility can be combined
with that of the two larger distinct primes. -/
theorem full_term_iff_with_cofactor {m p q i : ℕ} (hm : 0 < m) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hpSize : 4*m^2 < p) (hmSupply : m ∣ (m*p*q+i).centralBinom) :
    m*p*q ∣ (m*p*q+i).centralBinom ↔ p*q ∣ (m*p*q+i).centralBinom := by
  have hSq : m ≤ m^2 := by
    simpa only [pow_two,mul_one] using Nat.mul_le_mul_left m (show 1 ≤ m by omega)
  have hmP : m < p := by omega
  have hmPcop : m.Coprime p := (Nat.coprime_of_lt_prime hm.ne' hmP hp).symm
  have hmQcop : m.Coprime q := (Nat.coprime_of_lt_prime hm.ne' (hmP.trans hpq) hq).symm
  constructor
  · intro h
    exact (show p*q ∣ m*p*q from ⟨m,by ring⟩).trans h
  · intro h
    apply dvd_trans (dvd_of_eq (mul_assoc m p q))
    exact (hmPcop.mul_right hmQcop).mul_dvd_of_dvd_of_dvd hmSupply h

/-- If the fixed cofactor divides i+1, Catalan integrality supplies its
valuation. In this case the ratio tests decide the entire term. -/
theorem full_term_iff_of_cofactor_dvd_succ {m p q i : ℕ} (hm : 0 < m) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hpSize : 4*m^2 < p) (hmOffset : m ∣ i+1) :
    m*p*q ∣ (m*p*q+i).centralBinom ↔ p*q ∣ (m*p*q+i).centralBinom := by
  have hmTerm : m ∣ m*p*q := (dvd_mul_right m p).trans (dvd_mul_right (m*p) q)
  have hmCatalan : m ∣ m*p*q+i+1 := by
    simpa only [Nat.add_assoc] using dvd_add hmTerm hmOffset
  exact full_term_iff_with_cofactor hm hp hq hpq hpSize
    (hmCatalan.trans (Nat.succ_dvd_centralBinom _))

theorem full_term_top_band {m p q i : ℕ} (hm : 0 < m) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hpSize : 4*m^2 < p) (hi : 2*i < p) (hmOffset : m ∣ i+1)
    (hL : (4*m^2-1)*p ≤ 2*(m*q)) (hU : q < 2*(m*p)) :
    m*p*q ∣ (m*p*q+i).centralBinom :=
  (full_term_iff_of_cofactor_dvd_succ hm hp hq hpq hpSize hmOffset).mpr
    (top_ratio_band_suffices hm hp hq hpq hpSize hi hL hU)

theorem small_example : 6586 ∣ (6587 : ℕ).centralBinom := by
  change 2*37*89 ∣ (2*37*89+1).centralBinom
  apply (full_term_iff_of_cofactor_dvd_succ (m := 2) (i := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mpr
  apply (twice_semiprime_iff (p := 37) (q := 89) (i := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)).mpr
  exact Or.inr (Or.inl (by decide))

#print axioms full_term_iff_with_cofactor
#print axioms full_term_iff_of_cofactor_dvd_succ
#print axioms full_term_top_band
#print axioms small_example

end Erdos396CofactorRatios
