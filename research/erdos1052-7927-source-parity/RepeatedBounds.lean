import Modular
import ShiftBounds

namespace Erdos1052Source7927

private def base (i : Fin 3) : ℕ := #[15853, 27541, 27949][i.val]!

-- Each pair stores an exponent and a divisor. Exponent zero marks a divisor of
-- the candidate itself. The remaining entries are divisors of a linear or cubic shift.
private def certificate : Array (Array (ℕ × ℕ)) :=
  #[#[(0, 83), (0, 5), (1, 7), (0, 23), (0, 7), (0, 29), (0, 5),
     (0, 41), (1, 5), (0, 13), (0, 19), (0, 5), (0, 11), (1, 5),
     (0, 31), (0, 17), (0, 5), (0, 59), (0, 7), (1, 29), (0, 653),
     (0, 5), (0, 13), (0, 11), (1, 73), (0, 7), (0, 5), (1, 41),
     (0, 223), (0, 19), (0, 53), (0, 5), (0, 7), (1, 5), (0, 11),
     (0, 13), (0, 5), (1, 7), (0, 71), (0, 7), (0, 229), (0, 5)],
  #[(1, 47), (0, 7), (0, 5), (3, 31), (0, 11), (0, 23), (0, 211),
     (0, 5), (0, 7), (1, 5), (0, 31), (0, 53), (0, 5), (0, 17),
     (1, 5), (0, 7), (0, 421), (0, 5), (0, 569), (0, 29), (0, 149),
     (0, 37), (0, 5), (0, 47), (1, 5), (1, 13), (0, 11), (0, 5),
     (0, 23), (0, 7), (0, 13), (0, 59), (0, 5), (0, 571), (0, 67),
     (0, 167), (0, 7), (0, 5), (0, 1229), (1, 5), (1, 23), (0, 31)],
  #[(0, 19), (3, 31), (0, 23), (0, 5), (0, 7), (0, 13), (1, 41),
     (0, 563), (0, 5), (1, 7), (0, 11), (0, 7), (0, 401), (0, 5),
     (0, 239), (0, 643), (1, 7), (0, 167), (0, 5), (0, 19), (1, 5),
     (0, 11), (0, 317), (0, 5), (0, 79), (0, 7), (1, 13), (0, 41),
     (0, 5), (1, 281), (0, 17), (0, 13), (0, 7), (0, 5), (0, 37),
     (0, 83), (1, 227), (0, 53), (0, 5), (0, 7), (1, 5), (0, 0)]]

private def witness (i : Fin 3) (j : Fin 42) : ℕ × ℕ :=
  (certificate[i.val]!)[j.val]!

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem smallCubicRows :
    ∀ i : Fin 3, ∀ j : Fin 42,
      let q := base i + 47562 * j.val
      q < 1977991 →
      let w := witness i j
      if w.1 = 0 then 2 ≤ w.2 ∧ w.2 < q ∧ w.2 ∣ q
      else w.2.Prime ∧ w.2 < 1899 ∧ w.2 ≠ 2 ∧ w.2 ≠ 19 ∧ w.2 ≠ 1783 ∧
        w.2 ∣ q ^ w.1 + 1 ∧ (w.1 = 1 ∨ w.1 = 3) := by
  decide +kernel

private theorem liftResidue {z r m : ℕ} (hr : z % 7927 = r)
    (hz6 : z % 6 = 1) (hm : m < 6) (hrm : (r + m) % 6 = 1) :
    ∃ j : ℕ, z = (r + 7927*m) + 47562*j := by
  let l := z/7927
  have h := Nat.mod_add_div z 7927
  rw [hr] at h
  change r + 7927*l = z at h
  have hmod := congrArg (fun x : ℕ => x%6) h
  change (r + 7927*l)%6 = z%6 at hmod
  rw [Nat.add_mod r (7927*l) 6, Nat.mul_mod 7927 l 6,
    show (7927:ℕ)%6 = 1 by decide, one_mul, Nat.mod_mod,
    ← Nat.add_mod r l 6, hz6] at hmod
  have hlmod : l%6 = m := by omega
  have hdiv := Nat.mod_add_div l 6
  rw [hlmod] at hdiv
  exact ⟨l/6, by omega⟩

private theorem cubic_prime_floor {z : ℕ} (hprime : z.Prime) (hz6 : z % 6 = 1)
    (hr : z % 7927 = 7926 ∨ z % 7927 = 3760 ∨ z % 7927 = 4168)
    (h1 : Permitted (z+1)) (h3 : Permitted (z^3+1)) :
    1977991 ≤ z := by
  by_contra hbound
  have hlt : z < 1977991 := by omega
  obtain ⟨i, j, hj⟩ : ∃ i : Fin 3, ∃ j : ℕ, z = base i + 47562 * j := by
    rcases hr with h | h | h
    · obtain ⟨j, hj⟩ := liftResidue h hz6 (show 1 < 6 by decide) (by decide)
      exact ⟨0, j, hj⟩
    · obtain ⟨j, hj⟩ := liftResidue h hz6 (show 3 < 6 by decide) (by decide)
      exact ⟨1, j, hj⟩
    · obtain ⟨j, hj⟩ := liftResidue h hz6 (show 3 < 6 by decide) (by decide)
      exact ⟨2, j, hj⟩
  have hj42 : j < 42 := by omega
  let f : Fin 42 := ⟨j, hj42⟩
  let w := witness i f
  have hr := smallCubicRows i f (hj ▸ hlt)
  change (if w.1 = 0 then 2 ≤ w.2 ∧ w.2 < base i + 47562*j ∧ w.2 ∣ base i + 47562*j
    else w.2.Prime ∧ w.2 < 1899 ∧ w.2 ≠ 2 ∧ w.2 ≠ 19 ∧ w.2 ≠ 1783 ∧
      w.2 ∣ (base i + 47562*j)^w.1+1 ∧ (w.1 = 1 ∨ w.1 = 3)) at hr
  rw [← hj] at hr
  by_cases hz : w.1 = 0
  · rw [if_pos hz] at hr
    exact Nat.not_prime_of_dvd_of_lt hr.2.2 hr.1 hr.2.1 hprime
  · rw [if_neg hz] at hr
    obtain ⟨hp, hlt', h2, h19, h1783, hd, ht⟩ := hr
    have hallowed : w.2 = 2 ∨ w.2 = 19 ∨ w.2 = 1783 := by
      rcases ht with he | he
      · exact h1 _ hp (by simpa only [he, pow_one] using hd) hlt'
      · exact h3 _ hp (by simpa only [he] using hd) hlt'
    exact hallowed.elim h2 (fun h => h.elim h19 h1783)

theorem odd_shift_dvd {z e : ℕ} (he : Odd e) : z+1 ∣ z^e+1 := by
  simpa only [one_pow] using he.nat_add_dvd_pow_add_pow z 1

/-- Lower bound for the whole prime power supplying the simple prime 7927. -/
theorem repeated_floor {z e : ℕ} (hprime : z.Prime) (hz6 : z % 6 = 1) (hz : 5777 ≤ z)
    (he : 2 ≤ e) (hd : 7927 ∣ z^e+1) (ha : Permitted (z^e+1))
    (hsq : ¬ 19^2 ∣ z^e+1) : 7738787715412653271 ≤ z^e := by
  have ho := exponent_odd hd
  have he3 : 3 ≤ e := by
    have hparity := Nat.odd_iff.mp ho
    omega
  by_cases hl : 1321 ∣ e
  · have hlarge : 1321 ≤ e := Nat.le_of_dvd ho.pos hl
    calc
      7738787715412653271 ≤ 5777^6 := by decide
      _ ≤ z^6 := Nat.pow_le_pow_left hz 6
      _ ≤ z^e := Nat.pow_le_pow_right hprime.pos (by omega)
  have hdz := odd_shift_dvd (z:=z) ho
  have h1 : Permitted (z+1) := fun r hr hh hlt => ha r hr (hh.trans hdz) hlt
  have hfloor : 1977991 ≤ z := by
    by_cases hm : 3 ∣ e
    · obtain ⟨k, hk⟩ := hm
      have hkodd : Odd k := ho.of_dvd_nat ⟨3, hk.trans (Nat.mul_comm _ _)⟩
      have h3d : z^3+1 ∣ z^e+1 := by rw [hk, pow_mul]; exact odd_shift_dvd hkodd
      exact cubic_prime_floor hprime hz6 (cubic_residues hd hl)
        h1 (fun r hr hh hlt => ha r hr (hh.trans h3d) hlt)
    · have hmod := coprime_exponent_residue hd hl hm
      have hdiv : 7927 ∣ z+1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have hb := (shift_floor hprime hz6 hdiv h1 (fun h => hsq (h.trans hdz))).1
      omega
  calc
    7738787715412653271 = 1977991^3 := by decide
    _ ≤ z^3 := Nat.pow_le_pow_left hfloor 3
    _ ≤ z^e := Nat.pow_le_pow_right hprime.pos he3

#print axioms cubic_prime_floor
#print axioms odd_shift_dvd
#print axioms repeated_floor

end Erdos1052Source7927
