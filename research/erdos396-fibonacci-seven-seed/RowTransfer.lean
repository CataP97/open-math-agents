import RankTransfer
import TraceFib

/-! Transfer seven consecutive trace rows to the three sieve indices. -/

namespace Erdos396SevenSeed

private theorem lift_fib_index {p d e : ℕ} (h : p ∣ Nat.fib d) (hde : d ∣ e) :
    p ∣ Nat.fib e :=
  h.trans (Nat.fib_dvd d e hde)

private theorem fib_double_of_lucas {p d : ℕ} (hp : p.Prime) (h : p ∣ lucas d) :
    p ∣ Nat.fib (2*d) := by
  rw [fib_double]
  exact hp.dvd_mul.mpr (Or.inr h)

theorem row_fib_indices {m p i : ℕ} (hm : Odd m) (hp : p.Prime) (hi : i < 7)
    (h : p ∣ (lucas (2*m) + 3) - i) :
    p = 5 ∨ p ∣ Nat.fib (12*m) ∨
      p ∣ Nat.fib (2*(m-1)) ∨ p ∣ Nat.fib (2*(m+1)) := by
  obtain ⟨hL2, hF2⟩ := odd_square_pair m hm
  obtain ⟨hL3, hF3⟩ := odd_neighbor_pair m hm
  interval_cases i
  · have hh : p ∣ lucas (m-1) * lucas (m+1) := by rw [hL3]; exact h
    rcases hp.dvd_mul.mp hh with hl | hr
    · exact Or.inr (Or.inr (Or.inl (fib_double_of_lucas hp hl)))
    · exact Or.inr (Or.inr (Or.inr (fib_double_of_lucas hp hr)))
  · have hh : p ∣ 5 * Nat.fib m ^ 2 := by
      rwa [show lucas (2*m) + 3 - 1 = 5 * Nat.fib m ^ 2 by omega] at h
    rcases hp.dvd_mul.mp hh with h5 | hf
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)).mp h5)
    · exact Or.inr (Or.inl (lift_fib_index (hp.dvd_of_dvd_pow hf) ⟨12, by ring⟩))
  · have hh : p ∣ lucas (2*m) + 1 := by
      rwa [show lucas (2*m) + 3 - 2 = lucas (2*m) + 1 by omega] at h
    have hf : p ∣ Nat.fib (6*m) := by
      rw [fib_even_triple]
      exact hp.dvd_mul.mpr (Or.inr hh)
    exact Or.inr (Or.inl (lift_fib_index hf ⟨2, by ring⟩))
  · have hh : p ∣ lucas (2*m) := by
      rwa [show lucas (2*m) + 3 - 3 = lucas (2*m) by omega] at h
    exact Or.inr (Or.inl (lift_fib_index (fib_double_of_lucas hp hh) ⟨3, by ring⟩))
  · have hh : p ∣ lucas (2*m) - 1 := by
      rwa [show lucas (2*m) + 3 - 4 = lucas (2*m) - 1 by omega] at h
    have hf : p ∣ Nat.fib (6*m) := by
      rw [fib_even_triple]
      exact hp.dvd_mul.mpr (Or.inl (hp.dvd_mul.mpr (Or.inr hh)))
    exact Or.inr (Or.inl (lift_fib_index hf ⟨2, by ring⟩))
  · have hh : p ∣ lucas m ^ 2 := by
      rwa [show lucas (2*m) + 3 - 5 = lucas m ^ 2 by omega] at h
    exact Or.inr (Or.inl (lift_fib_index (fib_double_of_lucas hp
      (hp.dvd_of_dvd_pow hh)) ⟨6, by ring⟩))
  · have hh : p ∣ 5 * Nat.fib (m-1) * Nat.fib (m+1) := by
      rwa [show lucas (2*m) + 3 - 6 = 5 * Nat.fib (m-1) * Nat.fib (m+1) by omega] at h
    rcases hp.dvd_mul.mp hh with h5l | hr
    · rcases hp.dvd_mul.mp h5l with h5 | hl
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)).mp h5)
      · exact Or.inr (Or.inr (Or.inl (lift_fib_index hl ⟨2, by ring⟩)))
    · exact Or.inr (Or.inr (Or.inr (lift_fib_index hr ⟨2, by ring⟩)))

/-- At an admissible index, every prime factor of a row with rank
at most the current sieve cutoff is one of the four seed primes. -/
theorem seven_row_seed {m p r i B : ℕ} (hm : m % 72 = 29) (hp : p.Prime) (hi : i < 7)
    (hr : 0 < r) (hrB : r ≤ B)
    (hrough : ∀ q : ℕ, q.Prime → 3 < q → q ≤ B → ¬q ∣ (m-1)*m*(m+1))
    (hrank : ∀ d : ℕ, p ∣ Nat.fib d ↔ r ∣ d)
    (h : p ∣ (lucas (2*m) + 3) - i) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  have ho : Odd m := Nat.odd_iff.mpr (by omega)
  rcases row_fib_indices ho hp hi h with h5 | hmain | hleft | hright
  · exact Or.inr (Or.inr (Or.inl h5))
  all_goals
    have idx : r ∣ 12*m ∨ r ∣ 2*(m-1) ∨ r ∣ 2*(m+1) := by
      first
      | exact Or.inl ((hrank _).mp hmain)
      | exact Or.inr (Or.inl ((hrank _).mp hleft))
      | exact Or.inr (Or.inr ((hrank _).mp hright))
    rcases rank_seed_transfer hm hp hr hrB hrough idx (fun d ↦ (hrank d).mpr) with h2 | h3 | h7
    · exact Or.inl h2
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inr h7))

#print axioms row_fib_indices
#print axioms seven_row_seed

end Erdos396SevenSeed
