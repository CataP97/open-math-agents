import Saturation
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Dickson

/-! The exact binary obstruction for a Dickson trace shifted by three. -/

namespace Erdos396Saturation

open Polynomial

private def tracePair {R : Type*} [Ring R] (t : R) : ℕ → R × R
  | 0 => (2, t)
  | m + 1 =>
    let s := tracePair t m
    (s.2, t * s.2 - s.1)

private theorem tracePair_eval {R : Type*} [CommRing R] (t : R) (m : ℕ) :
    tracePair t m = ((dickson 1 (1 : R) m).eval t, (dickson 1 (1 : R) (m + 1)).eval t) := by
  induction m with
  | zero =>
    norm_num [tracePair]
  | succ m ih =>
    rw [tracePair, ih, dickson_add_two]
    simp only [eval_sub, eval_mul, eval_X, eval_C, one_mul]

private theorem map_tracePair {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (t : R) (m : ℕ) :
    (f (tracePair t m).1, f (tracePair t m).2) = tracePair (f t) m := by
  induction m with
  | zero => simp only [tracePair, map_ofNat]
  | succ m ih =>
    have h₁ : f (tracePair t m).1 = (tracePair (f t) m).1 := congrArg Prod.fst ih
    have h₂ : f (tracePair t m).2 = (tracePair (f t) m).2 := congrArg Prod.snd ih
    simp only [tracePair, map_sub, map_mul, h₁, h₂]

private theorem trace_initial :
    ∀ t : ZMod 16, tracePair t 12 = (2, t) := by decide +kernel

private theorem trace_period (t : ZMod 16) : Function.Periodic (tracePair t) 12 := by
  intro m
  induction m with
  | zero => exact trace_initial t
  | succ m ih =>
    rw [show m + 1 + 12 = m + 12 + 1 by omega]
    let step (s : ZMod 16 × ZMod 16) := (s.2, t * s.2 - s.1)
    exact congrArg step ih

private theorem trace_mod (t : ZMod 16) (m : ℕ) :
    tracePair t m = tracePair t (m % 12) := by
  have h := ((trace_period t).nat_mul (m / 12)) (m % 12)
  change tracePair t (m % 12 + (m / 12) * 12) = tracePair t (m % 12) at h
  rw [Nat.mul_comm (m / 12) 12, Nat.mod_add_div] at h
  exact h

private theorem trace_12_finite :
    ∀ (t : ZMod 16) (m : Fin 12), (tracePair t m.val).1 = 12 ↔
      t = 12 ∧ m.val % 2 = 1 := by decide +kernel

private theorem trace_three_finite :
    ∀ m : Fin 12, (tracePair (3 : ZMod 16) m.val).1 + 3 ≠ 0 := by decide +kernel

private theorem trace_eval_cast (t : ℤ) (m : ℕ) :
    (((dickson 1 (1 : ℤ) m).eval t : ℤ) : ZMod 16) = (tracePair (t : ZMod 16) m).1 := by
  have h := congrArg Prod.fst (map_tracePair (Int.castRingHom (ZMod 16)) t m)
  rw [tracePair_eval] at h
  exact h

private theorem sixteen_dvd_iff (a : ℤ) : (16 : ℤ) ∣ a ↔ (a : ZMod 16) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd a 16).symm

theorem sixteen_dvd_trace_add_four (t : ℤ) (m : ℕ) :
    (16 : ℤ) ∣ (dickson 1 (1 : ℤ) m).eval t + 4 ↔ t % 16 = 12 ∧ Odd m := by
  rw [sixteen_dvd_iff, Int.cast_add, Int.cast_ofNat,
    trace_eval_cast, trace_mod]
  have hzero : ∀ a : ZMod 16, a + 4 = 0 ↔ a = 12 := by decide +kernel
  have hparam : (t : ZMod 16) = 12 ↔ t % 16 = 12 := by
    simpa using ZMod.intCast_eq_intCast_iff' t 12 16
  have hodd : (m % 12) % 2 = 1 ↔ Odd m := by
    rw [Nat.odd_iff]
    omega
  rw [hzero]
  exact (trace_12_finite (t : ZMod 16) ⟨m % 12, Nat.mod_lt _ (by decide)⟩).trans
    (and_congr hparam hodd)

theorem not_sixteen_dvd_trace_three_add_three (m : ℕ) :
    ¬ (16 : ℤ) ∣ (dickson 1 (1 : ℤ) m).eval 3 + 3 := by
  rw [sixteen_dvd_iff, Int.cast_add, Int.cast_ofNat,
    trace_eval_cast, Int.cast_ofNat, trace_mod]
  exact trace_three_finite ⟨m % 12, Nat.mod_lt _ (by decide)⟩

theorem shifted_trace_witness_parameters {k n m : ℕ} {t : ℤ} (hk : 5 ≤ k)
    (hs : small k n) (hn : (n : ℤ) = (dickson 1 (1 : ℤ) m).eval t + 3) :
    t % 16 = 12 ∧ Odd m := by
  have h : (16 : ℤ) ∣ (n : ℤ) + 1 := by exact_mod_cast sixteen_dvd_add_one hk hs
  rw [hn, add_assoc] at h
  exact (sixteen_dvd_trace_add_four t m).mp h

theorem no_three_trace_shift {k n m : ℕ} (hk : 5 ≤ k) (hs : small k n)
    (hshift : (n : ℤ) = (dickson 1 (1 : ℤ) m).eval 3 + 2 ∨
      (n : ℤ) = (dickson 1 (1 : ℤ) m).eval 3 + 3) : False := by
  rcases hshift with h | h
  · have hd : (16 : ℤ) ∣ (n : ℤ) + 1 := by exact_mod_cast sixteen_dvd_add_one hk hs
    rw [h, add_assoc] at hd
    exact not_sixteen_dvd_trace_three_add_three m hd
  · exact (by decide : ¬ (3 : ℤ) % 16 = 12) (shifted_trace_witness_parameters hk hs h).1

#print axioms trace_initial
#print axioms trace_12_finite
#print axioms sixteen_dvd_trace_add_four
#print axioms not_sixteen_dvd_trace_three_add_three
#print axioms shifted_trace_witness_parameters
#print axioms no_three_trace_shift

end Erdos396Saturation
