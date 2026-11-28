import QuadraticDigitCovers
import OutputModeratePrimeDensity

/-! Uniform moderate-prime failure counts for quadratic endpoint parameters. -/

namespace Erdos396QuadraticTails

open Finset Erdos396ModeratePrimeTails Erdos396QuadraticPrimeDensity

noncomputable abbrev moderateFailures (f : ℕ → ℕ) (W N d : ℕ) : Finset ℕ :=
  Erdos396OutputTails.moderateFailures f W N d

theorem quadratic_moderate_prime_density {A B C W T d : ℕ}
    (hA : 0 < A) (hd : 2 ≤ d) (hD : 2496*W ≤ d)
    (hT : 2 ≤ T) (hSquareT : 24*d*W ≤ T)
    (hGood : ∀ p, p.Prime → T < p → GoodPrime A B C W p) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (2*d) * (moderateFailures (quadratic A B C) W N d).card ≤ N := by
  let P := (range (T+1)).filter Nat.Prime
  have hP : ∀ p ∈ P, Nat.Prime p := fun _ hp => (mem_filter.mp hp).2
  have hFixed := quadratic_finite_prime_failures_density_zero P hP A B C W (6*d) hA
  refine Erdos396OutputTails.moderate_prime_density hd ?_ hT ?_
    (fun p hp hpT => (hGood p hp hpT).output_good_prime) hFixed
  · exact (show 1248*(2*W) = 2496*W by ring).le.trans hD
  · exact (show 12*d*(2*W) = 24*d*W by ring).le.trans hSquareT

private def reflectedA : ℕ := 210*2310^2
private def reflectedB : ℕ := (420*673-13)*2310
private def reflectedC : ℕ := 95106342

theorem reflected_good_prime_of_large {p : ℕ} (hp : p.Prime) (hP : 14280 < p) :
    GoodPrime reflectedA reflectedB reflectedC 18 p := by
  let : Fact p.Prime := ⟨hp⟩
  have hNo₂₁₀ : ¬p ∣ 210 := fun h => (by omega : ¬p ≤ 210) (Nat.le_of_dvd (by decide) h)
  have hNo₂₃₁₀ : ¬p ∣ 2310 := fun h => (by omega : ¬p ≤ 2310) (Nat.le_of_dvd (by decide) h)
  have hLead : ¬p ∣ reflectedA := by
    intro hh
    rcases hp.dvd_mul.mp hh with h | h
    · exact hNo₂₁₀ h
    · exact hNo₂₃₁₀ (hp.dvd_of_dvd_pow h)
  have hNoZ : (2310 : ZMod p) ≠ 0 := hNo₂₃₁₀ ∘ (ZMod.natCast_eq_zero_iff 2310 p).mp
  refine ⟨hp,by omega,hLead,fun r hr => derivative_unit_mod_of_root ?_ hr⟩
  intro i hi hDisc
  have hDC : reflectedB^2+671*2310^2 = 4*reflectedA*reflectedC := by decide +kernel
  have hZDC := congrArg (fun x : ℕ => (x : ZMod p)) hDC
  push_cast at hZDC
  have hAZ : (reflectedA : ZMod p) = 210*(2310:ZMod p)^2 := by
    change ((210*2310^2 : ℕ) : ZMod p) = _
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hEq : (reflectedB : ZMod p)^2+4*reflectedA*i-4*reflectedA*reflectedC =
      (2310 : ZMod p)^2*(840*(i:ZMod p)-671) := by
    rw [← hZDC,hAZ]
    ring
  have hZero := sub_eq_zero.mpr hDisc
  rw [hEq] at hZero
  have hV : (((840*i:ℕ) : ZMod p)) = ((671:ℕ) : ZMod p) := by
    push_cast
    exact sub_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_left (pow_ne_zero _ hNoZ))
  have hI : 840*i < p := by omega
  have hVal := congrArg ZMod.val hV
  rw [ZMod.val_natCast_of_lt hI,ZMod.val_natCast_of_lt (by omega : 671 < p)] at hVal
  omega

/-- For the reflected quadratic family, primes up to N^(1/d) cause
failures for at most N/(2d) parameters once N is sufficiently large. -/
theorem reflected_moderate_prime_density {d : ℕ} (hd : 44928 ≤ d) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (2*d)*(moderateFailures reflectedEndpoint 18 N d).card ≤ N := by
  let T := 24*d*18+14281
  have hh := quadratic_moderate_prime_density
    (A := reflectedA) (B := reflectedB) (C := reflectedC) (W := 18) (T := T) (d := d)
    (by decide) (by omega) (by omega) (by dsimp [T]; omega) (by dsimp [T]; omega)
    (fun p hp hPT => reflected_good_prime_of_large hp (by dsimp [T] at hPT; omega))
  have he : reflectedEndpoint = quadratic reflectedA reflectedB reflectedC := funext reflected_endpoint_eq
  simpa only [he] using hh

#print axioms quadratic_moderate_prime_density
#print axioms reflected_good_prime_of_large
#print axioms reflected_moderate_prime_density

end Erdos396QuadraticTails
