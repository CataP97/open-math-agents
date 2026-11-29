import SeedSplits
import Mathlib.NumberTheory.LucasPrimality

/-! Transfer exact descending paths and Lucas certificates to a sparse support obstruction. -/

namespace Erdos1052FermatProgression

open Finset

private theorem binary_pow {m : ℕ} (x : ZMod m) (e : ℕ) : x^e = npowBinRec e x := by
  induction e with
  | zero => simp [npowBinRec_zero]
  | succ e ih => rw [pow_succ, npowBinRec_succ, ih]

theorem prime_from_lucas {n g : ℕ} (F : Finset (ℕ×ℕ))
    (factors : (∏ f ∈ F, f.1^f.2) = n-1)
    (primes : ∀ f ∈ F, f.1.Prime)
    (power : npowBinRec (n-1) (g : ZMod n) = 1)
    (tests : ∀ f ∈ F, npowBinRec ((n-1)/f.1) (g : ZMod n) ≠ 1) : n.Prime := by
  apply lucas_primality n (g : ZMod n)
  · rwa [binary_pow]
  · intro r hr hd
    rw [← factors] at hd
    obtain ⟨f,hf,hdiv⟩ := (hr.prime.dvd_finsetProd_iff fun f : ℕ×ℕ => f.1^f.2).mp hd
    have eq : r=f.1 := (Nat.prime_dvd_prime_iff_eq hr (primes f hf)).mp (hr.dvd_of_dvd_pow hdiv)
    rw [eq, binary_pow]
    exact tests f hf

theorem seed_coprime_from_mod {d v : ℕ} (h : Nat.Coprime d (fermatResidue d v+1)) :
    Nat.Coprime d (Nat.fermatNumber v) := by
  have eq : Nat.fermatNumber v % d = (fermatResidue d v+1)%d := by
    rw [Nat.fermatNumber, fermat_residue_correct, Nat.add_mod]
    simp [Nat.add_mod]
  change d.gcd (Nat.fermatNumber v) = 1
  rw [Nat.gcd_rec d (Nat.fermatNumber v), eq, ← Nat.gcd_rec d (fermatResidue d v+1)]
  exact h

inductive SeedPath (v : ℕ) : ℕ → Prop where
  | endFactor {m : ℕ} : Odd m → m%3=2 → ¬5 ∣ m →
      Nat.Coprime m (Nat.fermatNumber v) → SeedPath v m
  | primeStep {r m : ℕ} : r.Prime → r%3=1 → m ∣ r+1 → SeedPath v m → SeedPath v r

theorem obstructed_path {v p start : ℕ} {S : Finset ℕ}
    (support : SeedSupport v p S) (path : SeedPath v start) :
    ¬ (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ start → q=p ∨ q∈S) := by
  induction path with
  | @endFactor m odd mod3 no5 coprime =>
    intro closed
    obtain ⟨r,prime,dvd,res⟩ := prime_factor_two_mod_three mod3
    have not_two : r ≠ 2 := fun e => odd.not_two_dvd_nat (e ▸ dvd)
    rcases closed r prime not_two dvd with same | simple
    · have p_divides : p ∣ m := same ▸ dvd
      have one : p=1 := Nat.dvd_one.mp (by
        simpa only [coprime.gcd_eq_one] using Nat.dvd_gcd p_divides support.core_divides_seed)
      have := support.core_mod_three
      omega
    · exact no5 (support.simple_residue r simple res ▸ dvd)
  | @primeStep r m prime res div path ih =>
    intro closed
    have not_two : r ≠ 2 := by omega
    have mem : r∈S := (closed r prime not_two (dvd_refl r)).resolve_left (by
      intro e
      have := support.core_mod_three
      omega)
    apply ih
    intro t prime_t odd_t divides
    exact support.shift_covered r mem t prime_t odd_t (divides.trans div)

theorem path_excludes_seed_support {v p start : ℕ} {S : Finset ℕ}
    (divides : start ∣ Nat.fermatNumber v) (path : SeedPath v start) : ¬ SeedSupport v p S := by
  intro support
  exact obstructed_path support path (fun q prime _ d => support.seed_covered q prime (d.trans divides))

end Erdos1052FermatProgression

#print axioms Erdos1052FermatProgression.prime_from_lucas
#print axioms Erdos1052FermatProgression.seed_coprime_from_mod
#print axioms Erdos1052FermatProgression.obstructed_path
#print axioms Erdos1052FermatProgression.path_excludes_seed_support
