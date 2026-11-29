import SimpleSuccessors

/-! Kernel-checked successor tables for the smallest two possible extra primes. -/
namespace Erdos1052ThinSimpleMass

open Finset

theorem power_times_odd_part {p : ℕ} {A : Finset ℕ}
    (prime : p.Prime) (odd : p≠2) (cap : p≤49765)
    (floor : ∀ r∈A, 223≤r)
    (allowed : ∀ r, r.Prime → r≠2 → r∣p+1 → r∈A) :
    ∃ t : Fin 16, ∃ r∈insert 1 A, p=2^t.val*r-1 := by
  let k := (p+1).factorization 2
  let a := ordCompl[2] (p+1)
  have shift : p+1≠0 := by omega
  have split : 2^k*a=p+1 := Nat.ordProj_mul_ordCompl_eq_self _ _
  have aPos : 0<a := Nat.pos_of_ne_zero fun zero =>
    shift (by simpa only [zero,mul_zero] using split.symm)
  have aDiv : a∣p+1 := Nat.ordCompl_dvd _ _
  have oddPart : ¬2∣a := Nat.not_dvd_ordCompl Nat.prime_two shift
  have kPos : 1≤k := Nat.prime_two.factorization_pos_of_dvd shift
    (even_iff_two_dvd.mp (prime.odd_of_ne_two odd).add_one)
  have atLeastTwo : 2≤(2:ℕ)^k := by
    simpa using Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) kPos
  have first := Nat.mul_le_mul_right a atLeastTwo
  rw [split] at first
  have aCap : a≤25000 := by omega
  have fromPool {r : ℕ} (rPrime : r.Prime) (ra : r∣a) : r∈A :=
    allowed r rPrime (fun e => oddPart (e ▸ ra)) (ra.trans aDiv)
  have aAllowed : a∈insert 1 A := by
    by_cases one : a=1
    · simp [one]
    have aPrime : a.Prime := by
      by_contra composite
      have small := Nat.minFac_sq_le_self aPos composite
      have minIn := fromPool (Nat.minFac_prime one) (Nat.minFac_dvd a)
      have large := Nat.pow_le_pow_left (floor _ minIn) 2
      norm_num at large
      omega
    exact mem_insert_of_mem (fromPool aPrime (dvd_refl _))
  have powerCap : (2:ℕ)^k≤p+1 := by
    have h := Nat.mul_le_mul_left ((2:ℕ)^k) (show 1≤a by omega)
    simpa only [mul_one,split] using h
  have kCap : k<16 := by
    by_contra! high
    have h := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) high
    have impossible : (2:ℕ)^16≤p+1 := h.trans powerCap
    norm_num at impossible
    omega
  exact ⟨⟨k,kCap⟩, a, aAllowed, by change p=2^k*a-1; omega⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem first_table : ∀ t : Fin 16, ∀ r∈insert 1 availableMandatory,
    let p := 2^t.val*r-1
    13947≤p → p≤35500 → p∈({14271,15865,16383,19423,28543,31731,32767}:Finset ℕ) := by
  decide +kernel

theorem first_candidate {p : ℕ} (prime : p.Prime) (low : 13947≤p) (high : p≤35500)
    (allowed : ∀ r, r.Prime → r≠2 → r∣p+1 → r∈availableMandatory) : p=19423 := by
  obtain ⟨t, r, member, equation⟩ := power_times_odd_part prime (by omega) (by omega)
    (by decide) allowed
  have test := first_table t r member
  dsimp only at test
  rw [← equation] at test
  have candidates := test low high
  simp only [mem_insert, mem_singleton] at candidates
  have composite {d : ℕ} (one : 1<d) (small : d<p) (divides : d∣p) : False := by
    rcases (Nat.dvd_prime prime).mp divides with h | h <;> omega
  rcases candidates with rfl | rfl | rfl | h | rfl | rfl | rfl
  · exact (composite (d := 3) (by decide) (by decide) (by decide)).elim
  · exact (composite (d := 5) (by decide) (by decide) (by decide)).elim
  · exact (composite (d := 3) (by decide) (by decide) (by decide)).elim
  · exact h
  · exact (composite (d := 17) (by decide) (by decide) (by decide)).elim
  · exact (composite (d := 3) (by decide) (by decide) (by decide)).elim
  · exact (composite (d := 7) (by decide) (by decide) (by decide)).elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem second_table : ∀ t : Fin 16, ∀ r∈insert 1 (insert 19423 availableMandatory),
    let p := 2^t.val*r-1
    ¬ (49468≤p ∧ p≤49765) := by
  decide +kernel

theorem no_second_candidate {p : ℕ} (prime : p.Prime) (low : 49468≤p) (high : p≤49765)
    (allowed : ∀ r, r.Prime → r≠2 → r∣p+1 → r∈insert 19423 availableMandatory) : False := by
  obtain ⟨t, r, member, equation⟩ := power_times_odd_part prime (by omega) high
    (by decide) allowed
  have test := second_table t r member
  dsimp only at test
  rw [← equation] at test
  exact test ⟨low,high⟩

end Erdos1052ThinSimpleMass

#print axioms Erdos1052ThinSimpleMass.power_times_odd_part
#print axioms Erdos1052ThinSimpleMass.first_candidate
#print axioms Erdos1052ThinSimpleMass.no_second_candidate
