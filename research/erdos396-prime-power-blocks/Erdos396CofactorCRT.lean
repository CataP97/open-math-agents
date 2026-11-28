import Erdos396CofactorRatios
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.NormNum.Prime

/-! A congruence class that supplies the fixed cofactor of a window term. -/

namespace Erdos396CofactorCRT

open Finset

-- The digit-block count is the one used for the two-window reduction by @kaleidoKurt.
/-- Reducing one less than a multiple gives the largest available residue. -/
private theorem pred_mod {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : a ∣ b) :
    (b-1) % a = a-1 := by
  have h := Nat.mod_add_mod (b-1) a 1
  rw [Nat.sub_add_cancel hb, Nat.dvd_iff_mod_eq_zero.mp hd] at h
  have hlt := Nat.mod_lt (b-1) ha
  by_contra hn
  rw [Nat.mod_eq_of_lt (show (b-1)%a+1 < a by omega)] at h
  omega

private theorem maximal_block {p n T j : ℕ} (hp : p.Prime)
    (block : n / (p^T)^j % (p^T) = p^T - 1) :
    T ≤ n.centralBinom.factorization p := by
  let b := T*j
  let B := Nat.log p (n+n) + b + T + 1
  have hblock : n / p^b % (p^T) = p^T - 1 := by simpa only [b, pow_mul] using block
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp (show Nat.log p (n+n) < B by dsimp [B]; omega)]
  rw [← card_range T]
  apply card_le_card_of_injOn (fun i : ℕ => b+(i+1))
  · intro i hi
    have hit := mem_range.mp hi
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by change 1 ≤ b+(i+1); omega,
      by change b+(i+1) < B; dsimp [B]; omega⟩, ?_⟩
    have dv := Nat.pow_dvd_pow p (show i+1 ≤ T by omega)
    have hmod : n / p^b % p^(i+1) = p^(i+1)-1 := by
      rw [← Nat.mod_mod_of_dvd (n / p^b) dv, hblock]
      exact pred_mod (Nat.pow_pos hp.pos) (Nat.pow_pos hp.pos) dv
    have two : 2 ≤ p^(i+1) := by
      rw [pow_succ]
      exact hp.two_le.trans (Nat.le_mul_of_pos_left p (Nat.pow_pos hp.pos))
    have hscale := Nat.mul_le_mul_left (p^b)
      (show p^(i+1) ≤ (p^(i+1)-1) + (p^(i+1)-1) by omega)
    rw [Nat.mul_add] at hscale
    rw [pow_add, Nat.mod_mul, hmod]
    exact hscale.trans (Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _))
  · intro a _ b' _ h
    change b+(a+1) = b+(b'+1) at h
    omega

private def targetResidue (P i : ℕ) : ℕ := P^2*(P-1)+(i+P)%P^2

private theorem target_modEq {P i d : ℕ} (hd : d ∣ P^2) :
    targetResidue P i ≡ i+P [MOD d] := by
  have h : targetResidue P i ≡ (i+P)%P^2 [MOD P^2] :=
    Nat.ModEq.modulus_mul_add
  exact (h.of_dvd hd).trans ((Nat.mod_modEq (i+P) (P^2)).of_dvd hd)

private theorem block_of_target {p n e i : ℕ} (hp : p.Prime)
    (h : n ≡ targetResidue (p^e) i [MOD (p^e)^3]) :
    e ≤ n.centralBinom.factorization p := by
  apply maximal_block (j := 2) hp
  let P := p^e
  change n/P^2 % P = P-1
  have hP : 0 < P := pow_pos hp.pos _
  have hP2 : 0 < P^2 := pow_pos hP _
  have hLow : (i+P)%P^2 < P^2 := Nat.mod_lt _ hP2
  have hCap : P^2*(P-1)+P^2 = P^3 := by
    calc
      P^2*(P-1)+P^2 = P^2*((P-1)+1) := by ring
      _ = P^3 := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ P), show P^3 = P^2*P by ring]
  have hTarget : targetResidue P i < P^3 := by
    unfold targetResidue
    exact (Nat.add_lt_add_left hLow _).trans_le hCap.le
  have hRem : n%P^3 = targetResidue P i :=
    (show n%P^3 = targetResidue P i%P^3 from h).trans (Nat.mod_eq_of_lt hTarget)
  calc
    n/P^2 % P = (n%P^3)/P^2 := by rw [show P^3 = P^2*P by ring, Nat.mod_mul_right_div_self]
    _ = targetResidue P i / P^2 := by rw [hRem]
    _ = P-1 := by
      unfold targetResidue
      rw [Nat.mul_add_div hP2, Nat.div_eq_of_lt hLow, add_zero]

private theorem dvd_from_factorization {m x : ℕ} (hm : m ≠ 0)
    (h : ∀ p ∈ m.primeFactors, p^m.factorization p ∣ x) : m ∣ x := by
  by_cases hx : x = 0
  · simp [hx]
  apply (Nat.factorization_le_iff_dvd hm hx).mp
  intro p
  by_cases hp : p ∈ m.primeFactors
  · exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hx).mp (h p hp)
  · rw [← Nat.support_factorization] at hp
    simp only [Finsupp.notMem_support_iff.mp hp, zero_le]

/-- For every positive fixed cofactor and offset, one unit class of
products modulo m² supplies the entire cofactor in the middle binomial. -/
theorem exists_cofactor_residue (m i : ℕ) (hm : 0 < m) :
    ∃ c : ℕ, c.Coprime (m^2) ∧ ∀ u : ℕ, u ≡ c [MOD m^2] →
      m ∣ (m*u+i).centralBinom := by
  classical
  let P (p : ℕ) := p^m.factorization p
  have hPrime (p : ℕ) (hp : p ∈ m.primeFactors) : p.Prime :=
    Nat.prime_of_mem_primeFactors hp
  have hPpos (p : ℕ) (hp : p ∈ m.primeFactors) : 0 < P p :=
    pow_pos (hPrime p hp).pos _
  have hPdvd (p : ℕ) : P p ∣ m := Nat.ordProj_dvd m p
  have hPair : Set.Pairwise (↑m.primeFactors : Set ℕ)
      (fun p q => ((P p)^3).Coprime ((P q)^3)) := by
    intro p hp q hq hne
    have hc := (Nat.coprime_primes (hPrime p hp) (hPrime q hq)).mpr hne
    exact (((hc.pow_left _).pow_right _).pow_left 3).pow_right 3
  let b := Nat.chineseRemainderOfFinset (fun p => targetResidue (P p) i)
    (fun p => (P p)^3) m.primeFactors (fun p hp => pow_ne_zero _ (hPpos p hp).ne') hPair
  let n := i*m^3+b.val
  have hGe : i ≤ n := by
    have hm1 : 1 ≤ m^3 := Nat.succ_le_of_lt (pow_pos hm _)
    calc
      i = i*1 := (mul_one _).symm
      _ ≤ i*m^3 := Nat.mul_le_mul_left _ hm1
      _ ≤ _ := Nat.le_add_right _ _
  have hMod : n ≡ b.val [MOD m^3] := by
    dsimp only [n]
    rw [mul_comm i (m^3)]
    exact Nat.ModEq.modulus_mul_add
  have hLocal (p : ℕ) (hp : p ∈ m.primeFactors) :
      n ≡ targetResidue (P p) i [MOD (P p)^3] :=
    (hMod.of_dvd (pow_dvd_pow_of_dvd (hPdvd p) 3)).trans (b.prop p hp)
  have hSmall (p : ℕ) (hp : p ∈ m.primeFactors) : P p ∣ n-i := by
    have h1 := (hLocal p hp).of_dvd (dvd_pow_self (P p) (by decide : 3 ≠ 0))
    have h2 := target_modEq (P := P p) (i := i) (dvd_pow_self (P p) (by decide : 2 ≠ 0))
    have h3 : i+P p ≡ i [MOD P p] := by simp [Nat.ModEq]
    exact ((h1.trans (h2.trans h3)).symm).dvd'
  obtain ⟨c,hC⟩ := dvd_from_factorization hm.ne' hSmall
  have hnForm : n = m*c+i := by omega
  have hCop : m.Coprime c := by
    apply Nat.coprime_of_dvd
    intro p hp hpm hpc
    have hpM : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpm,hm.ne'⟩
    have hE : 0 < m.factorization p := hp.factorization_pos_of_dvd hm.ne' hpm
    have hPP : p*P p ∣ (P p)^2 := by
      rw [pow_two]
      exact Nat.mul_dvd_mul_right (dvd_pow_self p hE.ne') _
    have hM : n ≡ i+P p [MOD p*P p] :=
      ((hLocal p hpM).of_dvd (hPP.trans (Nat.pow_dvd_pow _ (by decide : 2 ≤ 3)))).trans
        (target_modEq hPP)
    have hD : p*P p ∣ n-i := by
      rw [hC, mul_comm m c]
      exact Nat.mul_dvd_mul hpc (hPdvd p)
    have hI : i ≡ n [MOD p*P p] := Nat.modEq_of_dvd' hGe hD
    have hBad : p*P p ∣ P p := by
      simpa only [Nat.add_sub_cancel_left] using (hI.trans hM).dvd'
    have hTooBig := Nat.mul_lt_mul_of_pos_right hp.one_lt (hPpos p hpM)
    rw [one_mul] at hTooBig
    exact (not_le_of_gt hTooBig) (Nat.le_of_dvd (hPpos p hpM) hBad)
  refine ⟨c,hCop.symm.pow_right 2,?_⟩
  intro u hu
  have hLift : m*u+i ≡ n [MOD m^3] := by
    rw [hnForm,pow_succ' m 2]
    exact (hu.mul_left' m).add_right i
  apply dvd_from_factorization hm.ne'
  intro p hp
  have hM := (hLift.of_dvd (pow_dvd_pow_of_dvd (hPdvd p) 3)).trans (hLocal p hp)
  exact ((hPrime p hp).pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mpr
    (block_of_target (hPrime p hp) hM)

#print axioms exists_cofactor_residue


open Erdos396CofactorRatios (full_term_iff_with_cofactor top_ratio_band_suffices)

/-- Compatible reduced residue classes for the two primes make the
full term divide whenever their ratio lies in the highest carry band. -/
theorem exists_classes_for_top_band (m i : ℕ) (hm : 0 < m) :
    ∃ c : ℕ, c.Coprime (m^2) ∧ ∀ p q : ℕ, p.Prime → q.Prime →
      p < q → 4*m^2 < p → 2*i < p →
      p ≡ 1 [MOD m^2] → q ≡ c [MOD m^2] →
      (4*m^2-1)*p ≤ 2*(m*q) → q < 2*(m*p) →
      m*p*q ∣ (m*p*q+i).centralBinom := by
  obtain ⟨c,hCop,hRes⟩ := exists_cofactor_residue m i hm
  refine ⟨c,hCop,?_⟩
  intro p q hp hq hpq hSize hi hPmod hQmod hLo hHi
  have hProd : p*q ≡ c [MOD m^2] := by
    simpa only [one_mul] using hPmod.mul hQmod
  have hmD : m ∣ (m*p*q+i).centralBinom := by
    simpa only [← mul_assoc] using hRes (p*q) hProd
  exact (full_term_iff_with_cofactor hm hp hq hpq hSize hmD).mpr
    (top_ratio_band_suffices hm hp hq hpq hSize hi hLo hHi)

theorem cofactor_three_example : 1308117 ∣ (1308117 : ℕ).centralBinom := by
  have hVal := block_of_target (p := 3) (n := 1308117) (e := 1) (i := 0)
    (by decide) (by decide)
  have h3 : 3 ∣ (1308117 : ℕ).centralBinom :=
    ((by decide : Nat.Prime 3).dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero _)).mpr hVal
  have hp : Nat.Prime 271 := by norm_num
  have hq : Nat.Prime 1609 := by norm_num
  change 3*271*1609 ∣ (3*271*1609+0).centralBinom
  apply (full_term_iff_with_cofactor (m := 3) (p := 271) (q := 1609) (i := 0)
    (by decide) hp hq (by decide) (by decide) h3).mpr
  exact top_ratio_band_suffices (m := 3) (p := 271) (q := 1609) (i := 0)
    (by decide) hp hq (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms exists_classes_for_top_band
#print axioms cofactor_three_example

end Erdos396CofactorCRT
