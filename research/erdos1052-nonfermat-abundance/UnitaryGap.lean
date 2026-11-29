import DenominatorGap
import RegisteredMass
import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! The unmarked odd prime powers must supply a large denominator. -/

namespace Erdos1052NonFermat

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

theorem mass_as_ratio (S : Finset ℕ) (e : ℕ→ℕ) (valid : ∀ p∈S, p≠0) :
    mass S e = (↑(∏ p∈S, (1+p^(e p))) : ℚ) / (↑(∏ p∈S, p^(e p)) : ℚ) := by
  unfold mass
  push_cast
  rw [←Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have h0 : (p:ℚ) ≠ 0 := by exact_mod_cast (valid p hp)
  field_simp [pow_ne_zero _ h0]
  ring

theorem unitary_mass {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n) :
    mass n.primeFactors n.factorization = 2 := by
  rw [mass_as_ratio _ _ (fun _ hp => (Nat.prime_of_mem_primeFactors hp).ne_zero),
      prod_eq_two_mul perfect, prod_primeFactors_pow_self perfect.2.ne']
  have nz : (n:ℚ) ≠ 0 := by exact_mod_cast perfect.2.ne'
  push_cast
  field_simp [nz]

def outside (n : ℕ) : Finset ℕ := (n.primeFactors.erase 2) \ marked n

def outsideDenominator (n : ℕ) : ℕ := ∏ p ∈ outside n, p^(n.factorization p)

private theorem marked_subset (n : ℕ) : marked n ⊆ n.primeFactors.erase 2 := by
  intro p hp
  obtain ⟨hr,_⟩ := mem_filter.mp hp
  obtain ⟨hpf,hne,_⟩ := mem_filter.mp hr
  exact mem_erase.mpr ⟨hne,hpf⟩

private theorem outside_prime {n p : ℕ} (hp : p ∈ outside n) : p.Prime :=
  Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_sdiff.mp hp).1)

theorem component_balance {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < n.factorization 2) :
    let A := ∏ p∈outside n, (1+p^(n.factorization p))
    let b := 1+1/(2:ℚ)^(n.factorization 2)
    2*(outsideDenominator n:ℚ) = (A:ℚ)*b*mass (marked n) n.factorization := by
  let A : ℕ := ∏ p∈outside n, (1+p^(n.factorization p))
  let D := outsideDenominator n
  let b : ℚ := 1+1/(2:ℚ)^(n.factorization 2)
  have two : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,Nat.dvd_of_factorization_pos ha.ne',perfect.2.ne'⟩
  have full := unitary_mass perfect
  unfold mass at full
  rw [←prod_erase_mul _ _ two, ←prod_sdiff (s₂:=n.primeFactors.erase 2) (marked_subset n)] at full
  change (mass (outside n) n.factorization * mass (marked n) n.factorization) * b = 2 at full
  have display : mass (outside n) n.factorization = (A:ℚ)/(D:ℚ) :=
    mass_as_ratio _ _ (fun _ hp => (outside_prime hp).ne_zero)
  rw [display] at full
  have both : D ≠ 0 := prod_ne_zero_iff.mpr
    (fun _ hp => pow_ne_zero _ (outside_prime hp).ne_zero)
  have qnz : (D:ℚ) ≠ 0 := by exact_mod_cast both
  change 2*(D:ℚ) = (A:ℚ)*b*mass (marked n) n.factorization
  calc
    _ = (((A:ℚ)/(D:ℚ)) * mass (marked n) n.factorization) * b * (D:ℚ) :=
      congrArg (fun x : ℚ => x*(D:ℚ)) full.symm
    _ = (((A:ℚ)/(D:ℚ)) * (D:ℚ)) * b * mass (marked n) n.factorization := by ac_rfl
    _ = _ := by rw [div_mul_cancel₀ _ qnz]

/-- When the odd multiplier is at least three, the outer denominator grows
at least quadratically in the dyadic modulus of the repeated seed primes. -/
theorem outside_denominator_grows {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < n.factorization 2) (hs : 2 ≤ (n.factorization 2).factorization 2)
    (oddPart : 3 ≤ ordCompl[2] (n.factorization 2)) :
    let K := 2^((n.factorization 2).factorization 2+2)
    K^2 < 6*outsideDenominator n := by
  let a := n.factorization 2
  let s := a.factorization 2
  let K : ℕ := 2^(s+2)
  let A : ℕ := ∏ p∈outside n, (1+p^(n.factorization p))
  let b : ℚ := 1+1/(2:ℚ)^a
  let w := mass (marked n) n.factorization
  have s1 : 1 ≤ s := (by decide : (1:ℕ) ≤ 2).trans hs
  have even : Even a := even_iff_two_dvd.mpr (by
    have dv := (Nat.prime_two.pow_dvd_iff_le_factorization ha.ne').mpr s1
    simpa only [pow_one] using dv)
  have limited : 2*(s+2) ≤ a := (binary_cutoff s s1).trans (by
    change 3*(2:ℕ)^s ≤ a
    calc
      _ = 2^s*3 := by ring
      _ ≤ 2^s*(ordCompl[2] a) := Nat.mul_le_mul_left _ oddPart
      _ = a := Nat.ordProj_mul_ordCompl_eq_self _ _)
  have kBig : 0 < K := by dsimp [K]; positivity
  have castBig : 0 < (K:ℚ) := by exact_mod_cast kBig
  have k1 : 1 ≤ (K:ℚ) := by exact_mod_cast Nat.succ_le_of_lt kBig
  have pw : (K:ℚ)^2 ≤ (2:ℚ)^a := by
    dsimp only [K]
    push_cast
    rw [←pow_mul, Nat.mul_comm (s+2)]
    exact pow_le_pow_right₀ (by norm_num) limited
  have binaryBound : b ≤ 1+1/(K:ℚ)^2 :=
    add_le_add_right (one_div_le_one_div_of_le (by positivity) pw) 1
  have markedBound : w ≤ 1+2/((K:ℚ)*((K:ℚ)+2)) := by
    simpa only [step, if_pos hs, K, w] using marked_mass ha even
  have w1 : 1 ≤ w := by
    apply Finset.one_le_prod
    exact fun p _ => le_add_of_nonneg_right (by positivity)
  have b1 : 1 < b := by
    dsimp [b]
    exact lt_add_of_pos_right _ (by positivity)
  have a1 : 0 < A := prod_pos (fun _ _ => by positivity)
  have combined := combined_mass k1 (zero_le_one.trans w1) binaryBound markedBound
  exact denominator_gap kBig a1 b1 w1 combined (component_balance perfect ha)

end Erdos1052NonFermat

#print axioms Erdos1052NonFermat.unitary_mass
#print axioms Erdos1052NonFermat.component_balance
#print axioms Erdos1052NonFermat.outside_denominator_grows
