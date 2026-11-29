import Mathlib.NumberTheory.Fermat

/-! Exact finite scanning of the strengthened prime-divisor progression for Fermat numbers. -/

namespace Erdos1052FermatProgression

def squareMod (p : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x % p
  | v+1, x => squareMod p v ((x*x)%p)

theorem square_mod_correct (p v x : ℕ) :
    squareMod p v x = x^(2^v) % p := by
  induction v generalizing x with
  | zero => simp [squareMod]
  | succ v ih =>
    rw [squareMod, ih, ← Nat.pow_mod, ← pow_two, ← pow_mul,
      show (2:ℕ)^(v+1) = 2*2^v from pow_succ' 2 v]

def fermatResidue (p v : ℕ) : ℕ := squareMod p v 2

theorem fermat_residue_correct (p v : ℕ) :
    fermatResidue p v = 2^(2^v) % p :=
  square_mod_correct p v 2

def scanBlock (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, base => test base
  | w+1, base => scanBlock test w base && scanBlock test w (base+2^w)

theorem scan_block_sound {test : ℕ → Bool} {w base k : ℕ}
    (h : scanBlock test w base = true) (lo : base ≤ k) (hi : k < base+2^w) :
    test k = true := by
  induction w generalizing base with
  | zero =>
    simp only [pow_zero] at hi
    have able : k = base := by omega
    subst k
    exact h
  | succ w ih =>
    simp only [scanBlock, Bool.and_eq_true] at h
    by_cases below : k < base+2^w
    · exact ih h.1 lo below
    · have hi' : k < base+2^w+2^w := by
        rw [pow_succ, Nat.mul_two] at hi
        omega
      exact ih h.2 (by omega) hi'

def point (v k : ℕ) : ℕ :=
  k * 2^(v+2) + 1

def scanPredicate (v k : ℕ) : Bool :=
  let p := point v k
  if p%3 = 2 then
    if fermatResidue p v + 1 = p then decide (v=23 ∧ p=167772161)
    else true
  else true

theorem successful_point {v k : ℕ} (h : scanPredicate v k = true)
    (pmod : point v k % 3 = 2) (hd : point v k ∣ Nat.fermatNumber v) :
    v=23 ∧ point v k=167772161 := by
  let p := point v k
  have ppos : 0 < p := by simp [p, point]
  have pgt : 1 < p := by
    change p % 3 = 2 at pmod
    omega
  have rem := Nat.mod_lt ((2:ℕ)^(2^v)) ppos
  have sum_mod : (2^(2^v)%p+1)%p = 0 := by
    have eq := Nat.dvd_iff_mod_eq_zero.mp hd
    change (2^(2^v)+1)%p=0 at eq
    rw [Nat.add_mod, Nat.mod_eq_of_lt pgt] at eq
    exact eq
  have eq : fermatResidue p v+1 = p := by
    rw [fermat_residue_correct]
    by_contra! different
    have lt : (2^(2^v)%p)+1 < p := by omega
    rw [Nat.mod_eq_of_lt lt] at sum_mod
    omega
  simpa [scanPredicate, p, pmod, eq] using h

theorem progression_range {v p : ℕ} (v20 : 20 ≤ v) (hp : p.Prime)
    (bounded : p < 2^38) (hd : p ∣ Nat.fermatNumber v) :
    ∃ k, p = point v k ∧ v < 36 ∧ k < 2^(36-v) := by
  obtain ⟨k, value⟩ := Nat.fermat_primeFactors_one_lt v p (by omega) hp hd
  change p = point v k at value
  have kpos : 0 < k := by
    by_contra! zero
    have : k = 0 := by omega
    simp [this, point] at value
    exact hp.ne_one value
  have lt : k * 2^(v+2) < 2^38 := by
    have one : p = k*2^(v+2)+1 := value
    omega
  have pow_lt : 2^(v+2) < (2:ℕ)^38 :=
    lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right ((2:ℕ)^(v+2)) kpos) lt
  have vlt : v < 36 := by
    have e := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp pow_lt
    omega
  have eq : 2^(36-v)*(2:ℕ)^(v+2) = 2^38 := by
    rw [← pow_add, show 36-v+(v+2)=38 by omega]
  have bound : k < 2^(36-v) := by
    by_contra! le
    have contrary : 2^(36-v)*2^(v+2) ≤ k*2^(v+2) := Nat.mul_le_mul_right _ le
    rw [eq] at contrary
    exact (not_le_of_gt lt) contrary
  exact ⟨k, value, vlt, bound⟩

end Erdos1052FermatProgression

#print axioms Erdos1052FermatProgression.fermat_residue_correct
#print axioms Erdos1052FermatProgression.scan_block_sound
#print axioms Erdos1052FermatProgression.successful_point
#print axioms Erdos1052FermatProgression.progression_range
