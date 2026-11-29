import ConsecutiveRows

/-! Exact three-factor witness and congruence transfer for the small primes. -/

namespace Erdos396ConsecutiveQuartic

open Finset

def witnessPrimes : Finset ℕ := {2,3,5,7,13,17,37,73,109}

def sampleDepth (p : ℕ) : ℕ := if p=2 then 7 else if p=3 then 2 else if p=5 then 6 else 14

private theorem desc_three (n : ℕ) : n.descFactorial 3=n*(n-1)*(n-2) := by
  rw [Nat.descFactorial_eq_prod_range]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,Nat.sub_zero,one_mul]

private theorem endpoint_15 : endpoint 15=8177 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem witness_support : ((8177:ℕ).descFactorial 3).primeFactors = witnessPrimes := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem checked_cuts {p : ℕ} (hp : p∈witnessPrimes) :
    ((8177:ℕ).descFactorial 3).factorization p ≤ (carryCuts p (sampleDepth p) 8177).card ∧
      ((8177:ℕ).descFactorial 3).factorization p < sampleDepth p := by
  simp only [witnessPrimes,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- The member at parameter 15 meets the full registered divisibility
condition for a three-term window. -/
theorem concrete_witness : (endpoint 15).descFactorial 3 ∣ (endpoint 15).centralBinom := by
  rw [endpoint_15]
  let N : ℕ := 8177
  change N.descFactorial 3 ∣ N.centralBinom
  apply (Nat.factorization_le_iff_dvd (by decide +kernel) (Nat.centralBinom_ne_zero _)).mp
  intro p
  by_cases hP : p ∈ witnessPrimes
  · have hp : p.Prime := Nat.prime_of_mem_primeFactors (witness_support.symm ▸ hP)
    exact (checked_cuts hP).1.trans (carry_cuts_supply hp)
  · have hn : p ∉ (N.descFactorial 3).primeFactors := by
      dsimp only [N]
      rwa [witness_support]
    rw [←Nat.support_factorization,Finsupp.notMem_support_iff] at hn
    change (N.descFactorial 3).factorization p ≤ N.centralBinom.factorization p
    rw [hn]
    exact Nat.zero_le _

theorem endpoint_congruent {u v m : ℕ} (hu : u%6=3) (hv : v%6=3)
    (h : u ≡ v [MOD 6*m]) : endpoint u ≡ endpoint v [MOD m] := by
  have hu9 : 9 ≤ u^2 := Nat.pow_le_pow_left (by omega : 3 ≤ u) 2
  have hv9 : 9 ≤ v^2 := Nat.pow_le_pow_left (by omega : 3 ≤ v) 2
  have h3 := Nat.ModEq.sub (by omega : 3 ≤ u^2) (by omega : 3 ≤ v^2) (h.pow 2) (Nat.ModEq.refl 3)
  have h4 := Nat.ModEq.sub (by omega : 4 ≤ u^2) (by omega : 4 ≤ v^2) (h.pow 2) (Nat.ModEq.refl 4)
  have hR := h3.mul h4
  rw [←(rows hu).2.1,←(rows hv).2.1] at hR
  exact hR.mul_left_cancel' (by decide)

private theorem desc_three_congruent {n m d : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (h : n ≡ m [MOD d]) : n.descFactorial 3 ≡ m.descFactorial 3 [MOD d] := by
  have h1 := Nat.ModEq.sub (by omega : 1 ≤ n) (by omega : 1 ≤ m) h (Nat.ModEq.refl 1)
  have h2 := Nat.ModEq.sub hn hm h (Nat.ModEq.refl 2)
  rw [desc_three n,desc_three m]
  exact (h.mul h1).mul h2

private theorem full_valuation_congruent {x y p depth : ℕ} (hp : p.Prime)
    (hx : x≠0) (hy : y≠0) (h : x ≡ y [MOD p^depth]) (hVal : y.factorization p < depth) :
    x.factorization p = y.factorization p := by
  let e := y.factorization p
  have hY : p^e ∣ y := (hp.pow_dvd_iff_le_factorization hy).mpr le_rfl
  have hX := (h.dvd_iff (Nat.pow_dvd_pow p hVal.le)).mpr hY
  have hLo := (hp.pow_dvd_iff_le_factorization hx).mp hX
  have hHi : ¬ e+1 ≤ x.factorization p := by
    intro hBig
    have hDx : p^(e+1) ∣ x := (hp.pow_dvd_iff_le_factorization hx).mpr hBig
    have hDy := (h.dvd_iff (Nat.pow_dvd_pow p (by omega : e+1 ≤ depth))).mp hDx
    have hD := (hp.pow_dvd_iff_le_factorization hy).mp hDy
    change e+1 ≤ e at hD
    omega
  omega

/-- Any row-endpoint sharing the specified low digits of the checked
sample inherits its entire three-factor demand and enough supply. -/
theorem seed_digits_pay {n p : ℕ} (hn : 3 ≤ n) (hp : p.Prime) (hpw : p∈witnessPrimes)
    (h : n ≡ 8177 [MOD p^sampleDepth p]) : (n.descFactorial 3).factorization p ≤ n.centralBinom.factorization p := by
  have ha := (checked_cuts hpw).1
  have hb := (checked_cuts hpw).2
  have hD := desc_three_congruent (by omega : 2 ≤ n) (by decide) h
  have hn0 : n.descFactorial 3 ≠ 0 := by
    rw [desc_three]
    exact mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)
  have hm0 : (8177:ℕ).descFactorial 3 ≠ 0 := by decide +kernel
  have hEq := full_valuation_congruent hp hn0 hm0 hD hb
  calc
    _ = _ := hEq
    _ ≤ (carryCuts p (sampleDepth p) 8177).card := ha
    _ = (carryCuts p (sampleDepth p) n).card := congrArg Finset.card (carry_cuts_transfer h).symm
    _ ≤ _ := carry_cuts_supply hp

private theorem endpoint_formula (t : ℕ) :
    endpoint (6*t+3) = 6*(36*(t*(t+1))^2+11*(t*(t+1)))+5 := by
  let w := t*(t+1)
  have h := (rows (show (6*t+3)%6=3 by omega)).2.1
  have hSq : (6*t+3)^2=36*w+9 := by dsimp only [w]; ring
  rw [hSq,show 36*w+9-3=36*w+6 by omega,show 36*w+9-4=36*w+5 by omega] at h
  apply Nat.mul_left_cancel (by decide : 0<(6:ℕ))
  calc
    _ = (36*w+6)*(36*w+5) := h
    _ = _ := by change _ = 6*(6*(36*w^2+11*w)+5); ring

private theorem output_of_product_mod {t d : ℕ} (h : t*(t+1) ≡ 6 [MOD d]) :
    endpoint (6*t+3) ≡ 8177 [MOD 6*d] := by
  rw [endpoint_formula]
  exact ((((h.pow 2).mul_left 36).add (h.mul_left 11)).mul_left' 6).add_right 5

/-- One parameter class of period 600000 suffices at 2, 3 and 5. -/
theorem low_parameter_residues {t : ℕ} (ht : 2 ≤ t) (h : t ≡ 2 [MOD 600000]) :
    endpoint (6*t+3) ≡ 8177 [MOD 2^7] ∧
    endpoint (6*t+3) ≡ 8177 [MOD 3^2] ∧
    endpoint (6*t+3) ≡ 8177 [MOD 5^6] := by
  have hm := output_of_product_mod (h.mul (h.add_right 1))
  refine ⟨hm.of_dvd (by decide +kernel),hm.of_dvd (by decide +kernel),?_⟩
  have h5 := h.of_dvd (by decide : (5:ℕ)^5∣600000)
  have hminus : (5:ℕ)^5∣t-2 := (Nat.modEq_iff_dvd' ht).mp h5.symm
  have hplus : 5∣t+3 := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact (h5.of_dvd (by decide : 5∣(5:ℕ)^5)).add_right 3
  have hIdentity : t*(t+1)-6=(t-2)*(t+3) := by
    let a := t-2
    have ha : t=a+2 := by dsimp only [a]; omega
    calc
      _ = (a+2)*(a+2+1)-6 := by rw [←ha]
      _ = (a*(a+2+3)+6)-6 := by rw [show (a+2)*(a+2+1)=a*(a+2+3)+6 by ring]
      _ = _ := by change a*(a+2+3)+6-6=a*(t+3); rw [←ha,Nat.add_sub_cancel]
  have hpow : (5:ℕ)^6 ∣ t*(t+1)-6 := by
    rw [hIdentity,show (5:ℕ)^6=5^5*5 by decide]
    exact Nat.mul_dvd_mul hminus hplus
  have hge : 6 ≤ t*(t+1) := Nat.mul_le_mul ht (by omega : 3 ≤ t+1)
  exact (output_of_product_mod ((Nat.modEq_iff_dvd' hge).mpr hpow).symm).of_dvd (dvd_mul_left _ _)

/-- The sample at parameter 3 has three-term product 60, which removes
any chosen prime above 5 by just one parameter residue. -/
theorem residue_three_avoids {u p : ℕ} (hu : u%6=3) (hp : p.Prime) (hP : 5<p)
    (h : u ≡ 3 [MOD 6*p]) : ¬ p ∣ (endpoint u).descFactorial 3 := by
  have he := endpoint_congruent hu (by decide) h
  have h5 : endpoint 3=5 := by decide +kernel
  rw [h5] at he
  have hc := desc_three_congruent (show 2 ≤ endpoint u from (by decide : 2 ≤ 5).trans (rows hu).1) (by decide) he
  have h60 : (5:ℕ).descFactorial 3=60 := by decide +kernel
  rw [h60] at hc
  intro hd
  have hD : p ∣ 60 := (hc.dvd_iff dvd_rfl).mp hd
  have hF : p ∣ (5:ℕ).factorial := hD.trans (by decide)
  exact hP.not_ge (hp.dvd_factorial.mp hF)

/-- The moving interval is nonempty in the exact arithmetic of the family:
31 divides the third row at parameter 21 but supplies no carry. -/
theorem moving_interval_exception :
    31 ∣ (endpoint 21).descFactorial 3 ∧ ¬ 31 ∣ (endpoint 21).centralBinom := by
  rw [show endpoint 21=31901 by decide +kernel]
  refine ⟨by decide +kernel,?_⟩
  have hp : Nat.Prime 31 := by norm_num
  have hB : Nat.log 31 (31901+31901) < 4 := by decide +kernel
  have h0 : (31901:ℕ).centralBinom.factorization 31=0 := by
    rw [Nat.centralBinom_eq_two_mul_choose,two_mul (31901:ℕ),Nat.factorization_choose' hp hB]
    decide +kernel
  intro hd
  have hv := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero _) hd
  rw [h0] at hv
  exact (Nat.lt_irrefl 0) hv

#print axioms concrete_witness
#print axioms endpoint_congruent
#print axioms seed_digits_pay
#print axioms low_parameter_residues
#print axioms residue_three_avoids
#print axioms moving_interval_exception

end Erdos396ConsecutiveQuartic
