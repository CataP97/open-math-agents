import QuadraticRootClasses
import OutputDigitCovers

/-! Uniform digit and square-demand counts in simple quadratic root classes. -/

namespace Erdos396QuadraticTails

open Finset Erdos396QuadraticPrimeDensity Erdos396SmallPrimeDensity
structure GoodPrime (A B C W p : ℕ) : Prop where
  prime : p.Prime
  width : W ≤ p
  leading : ¬p ∣ A
  unit_on_roots : ∀ r ∈ rootClasses A B C W p, ¬p ∣ 2*A*r+B

private theorem quadratic_mod_eq {A B C t p : ℕ} :
    quadratic A B C (t%p) % p = quadratic A B C t % p := by
  have h : t%p ≡ t [MOD p] := by simp [Nat.ModEq]
  simpa only [quadratic,scaledQuadratic,one_mul,Nat.ModEq] using
    (((h.pow 2).mul_left A).add (h.mul_left B)).add_left C

theorem GoodPrime.output_good_prime {A B C W p : ℕ} (h : GoodPrime A B C W p) :
    Erdos396OutputTails.GoodPrime (quadratic A B C) W 2 p := by
  refine ⟨h.prime,h.width,fun _ => quadratic_mod_eq,root_classes_card h.prime h.leading B C W,?_⟩
  intro r hr
  have hEq : (fun u => quadratic A B C (r+p*u) / p) = quotientQuadratic A B C p r :=
    funext (quotient_quadratic_eq h.prime.pos A B C r)
  rw [hEq]
  exact quotient_fibers h.prime (h.unit_on_roots r hr)

abbrev digitCover (A B C W p b : ℕ) (R : Finset ℕ) : Finset ℕ :=
  Erdos396OutputTails.digitCover (quadratic A B C) W p b R

theorem digitCover_card {A B C W p : ℕ} (h : GoodPrime A B C W p) (b : ℕ)
    (R : Finset ℕ) : (digitCover A B C W p b R).card ≤ 2*W*R.card :=
  Erdos396OutputTails.digitCover_card h.output_good_prime b R

theorem mem_digitCover {A B C W p t b : ℕ} (h : GoodPrime A B C W p) (R : Finset ℕ)
    (hLow : quadratic A B C t % p < W) (hHigh : quadratic A B C t / p % p^b ∈ R) :
    t % p^(b+1) ∈ digitCover A B C W p b R :=
  Erdos396OutputTails.mem_digitCover h.output_good_prime R hLow hHigh

abbrev simpleFailures (A B C W N p : ℕ) : Finset ℕ :=
  Erdos396OutputTails.simpleFailures (quadratic A B C) W N p

theorem simple_failure_period_bound {A B C W N p b : ℕ} (h : GoodPrime A B C W p)
    (hPeriod : p^(b+1) ≤ N) :
    (simpleFailures A B C W N p).card * p^(b+1) ≤ 4*N*W*((p+1)/2)^b := by
  have hb := Erdos396OutputTails.simple_failure_period_bound h.output_good_prime hPeriod
  exact hb.trans_eq (by ring)

theorem simple_failure_geometric {A B C W N p r : ℕ} (h : GoodPrime A B C W p)
    (hp3 : 3 ≤ p) (hPeriod : p^(2*r+1) ≤ N) :
    (simpleFailures A B C W N p).card * p * 2^r ≤ 4*N*W := by
  have hb := Erdos396OutputTails.simple_failure_geometric h.output_good_prime hp3 hPeriod
  exact hb.trans_eq (by ring)

abbrev squareDemands (A B C W N p : ℕ) : Finset ℕ :=
  Erdos396OutputTails.squareDemands (quadratic A B C) W N p

theorem square_demand_period_bound {A B C W N p : ℕ} (h : GoodPrime A B C W p)
    (hPeriod : p^2 ≤ N) :
    (squareDemands A B C W N p).card * p^2 ≤ 4*N*W := by
  have hb := Erdos396OutputTails.square_demand_period_bound h.output_good_prime hPeriod
  exact hb.trans_eq (by ring)

#print axioms simple_failure_geometric
#print axioms square_demand_period_bound

end Erdos396QuadraticTails
