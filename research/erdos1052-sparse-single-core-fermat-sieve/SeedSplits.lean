import FermatProgression

/-! Coprime factors of a Fermat seed cannot both be charged to one core prime. -/

namespace Erdos1052FermatProgression

open Finset

structure SeedSupport (v p : ℕ) (S : Finset ℕ) : Prop where
  core_mod_three : p%3=2
  core_divides_seed : p ∣ Nat.fermatNumber v
  seed_covered : ∀ r : ℕ, r.Prime → r ∣ Nat.fermatNumber v → r=p ∨ r∈S
  simple_residue : ∀ r ∈ S, r%3=2 → r=5
  shift_covered : ∀ r ∈ S, ∀ t : ℕ, t.Prime → t ≠ 2 → t ∣ r+1 → t=p ∨ t∈S

theorem prime_factor_two_mod_three {m : ℕ} (hm : m%3=2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p%3=2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have two : 2 ≤ m := by omega
    obtain ⟨p, prime, div⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    by_cases yes : p%3=2
    · exact ⟨p, prime, div, yes⟩
    · obtain ⟨k, eq⟩ := div
      have p_one : p%3=1 := by
        by_contra! no
        have zero : p%3=0 := by omega
        rw [eq, Nat.mul_mod, zero, zero_mul, Nat.zero_mod] at hm
        omega
      have k_mod : k%3=2 := by
        rw [eq, Nat.mul_mod, p_one, one_mul, Nat.mod_mod] at hm
        exact hm
      have klt : k < m := by
        rw [eq]
        have kpos : 0 < k := by omega
        have := Nat.mul_lt_mul_of_pos_right prime.one_lt kpos
        simpa using this
      obtain ⟨q, qPrime, qDvd, qMod⟩ := ih k klt k_mod
      exact ⟨q, qPrime, qDvd.trans ⟨p, by rw [eq, Nat.mul_comm]⟩, qMod⟩

theorem fermat_dvd_from_mod {d v : ℕ} (h : (fermatResidue d v+1)%d=0) :
    d ∣ Nat.fermatNumber v := by
  apply Nat.dvd_iff_mod_eq_zero.mpr
  have eq : Nat.fermatNumber v % d = (fermatResidue d v+1)%d := by
    rw [Nat.fermatNumber, fermat_residue_correct, Nat.add_mod]
    simp [Nat.add_mod]
  exact eq.trans h

theorem five_not_in_seed {v : ℕ} (large : 2 ≤ v) : ¬ 5 ∣ Nat.fermatNumber v := by
  intro div
  obtain ⟨k, eq⟩ := Nat.fermat_primeFactors_one_lt v 5 (by omega) (by decide) div
  have kpos : 1 ≤ k := by
    by_contra! zero
    have k0 : k=0 := by omega
    simp [k0] at eq
  have bigger : (16:ℕ) ≤ 2^(v+2) :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 4 ≤ v+2)
  have less : 2^(v+2) ≤ k*2^(v+2) := by
    simpa using Nat.mul_le_mul_right (2^(v+2)) kpos
  omega

theorem residue_two_forces_core {v p d : ℕ} {S : Finset ℕ}
    (support : SeedSupport v p S) (large : 2 ≤ v)
    (d_seed : d ∣ Nat.fermatNumber v) (d_mod : d%3=2) : p ∣ d := by
  obtain ⟨r, prime, div, mod3⟩ := prime_factor_two_mod_three d_mod
  rcases support.seed_covered r prime (div.trans d_seed) with same | simple
  · simpa [same] using div
  · have r5 := support.simple_residue r simple mod3
    exact (five_not_in_seed large (r5 ▸ div.trans d_seed)).elim

theorem disjoint_split_impossible {v p A B : ℕ} {S : Finset ℕ}
    (large : 2 ≤ v) (a : A ∣ Nat.fermatNumber v) (b : B ∣ Nat.fermatNumber v)
    (ma : A%3=2) (mb : B%3=2) (coprime : Nat.Coprime A B) :
    ¬ SeedSupport v p S := by
  intro support
  have both := Nat.dvd_gcd (residue_two_forces_core support large a ma)
    (residue_two_forces_core support large b mb)
  have one : p=1 := Nat.dvd_one.mp (by simpa only [coprime.gcd_eq_one] using both)
  have impossible := support.core_mod_three
  omega

end Erdos1052FermatProgression

#print axioms Erdos1052FermatProgression.prime_factor_two_mod_three
#print axioms Erdos1052FermatProgression.fermat_dvd_from_mod
#print axioms Erdos1052FermatProgression.five_not_in_seed
#print axioms Erdos1052FermatProgression.residue_two_forces_core
#print axioms Erdos1052FermatProgression.disjoint_split_impossible
