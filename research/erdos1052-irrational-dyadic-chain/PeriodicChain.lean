import Mathlib

/-! The affine periodicity obstruction for a pure dyadic chain of odd primes. -/

namespace Erdos1052Unary

open Function

/-- In increasing order, a unary edge pays only a power of two. -/
structure DyadicPrimeChain where
  value : ℕ → ℕ
  exponent : ℕ → ℕ
  prime : ∀ j, (value j).Prime
  ne_two : ∀ j, value j ≠ 2
  positive : ∀ j, 0 < exponent j
  advance : ∀ j, value (j + 1) + 1 = 2 ^ exponent j * value j

namespace DyadicPrimeChain

theorem strictMono (C : DyadicPrimeChain) : StrictMono C.value := by
  apply strictMono_nat_of_lt_succ
  intro j
  have hpow : 2 ^ 1 ≤ 2 ^ C.exponent j := Nat.pow_le_pow_right (by decide) (C.positive j)
  have hmul := Nat.mul_le_mul_right (C.value j) hpow
  rw [pow_one, ← C.advance] at hmul
  have := (C.prime j).two_le
  omega

def shift (C : DyadicPrimeChain) (i : ℕ) : DyadicPrimeChain where
  value j := C.value (i + j)
  exponent j := C.exponent (i + j)
  prime j := C.prime (i + j)
  ne_two j := C.ne_two (i + j)
  positive j := C.positive (i + j)
  advance j := by simpa only [Nat.add_assoc] using C.advance (i + j)

end DyadicPrimeChain

private def block {R : Type*} [Ring R] (e : ℕ → ℕ) : ℕ → R → R
  | 0, x => x
  | j + 1, x => (2 : R) ^ e j * block e j x - 1

private theorem block_injective {R : Type*} [Field R] (h2 : (2 : R) ≠ 0)
    (e : ℕ → ℕ) (j : ℕ) : Injective (block e j : R → R) := by
  induction j with
  | zero => exact fun _ _ h => h
  | succ j ih =>
    intro x y h
    have hsame := congrArg (· + 1) h
    simp only [block, sub_add_cancel] at hsame
    exact ih (mul_left_cancel₀ (pow_ne_zero _ h2) hsame)

/-- Within at most the starting prime's number of repeated blocks, the affine
recurrence returns to zero modulo that prime. -/
theorem periodic_block_return (value exponent : ℕ → ℕ) {K : ℕ}
    (hprime : (value 0).Prime) (hodd : value 0 ≠ 2) (hper : Function.Periodic exponent K)
    (hstep : ∀ j < value 0 * K, value (j + 1) + 1 = 2 ^ exponent j * value j) :
    ∃ m : ℕ, 0 < m ∧ m ≤ value 0 ∧ value 0 ∣ value (m*K) := by
  let q := value 0
  have hq : q.Prime := hprime
  let : Fact q.Prime := ⟨hq⟩
  have hz : (2 : ZMod q) ≠ 0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp he
    exact hodd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  let F : ZMod q → ZMod q := block exponent K
  have hF : Injective F := block_injective hz exponent K
  have run (n j : ℕ) (hle : n * K + j ≤ q*K) :
      (value (n * K + j) : ZMod q) = block exponent j (value (n * K) : ZMod q) := by
    induction j with
    | zero => simp [block]
    | succ j ih =>
      have hu : exponent (n * K + j) = exponent j := by
        simpa only [Nat.add_comm (n*K) j, Nat.cast_id] using hper.nat_mul n j
      have hlt : n*K+j < q*K := by omega
      have hs := congrArg (fun m : ℕ => (m : ZMod q)) (hstep (n*K+j) hlt)
      push_cast at hs
      rw [← Nat.add_assoc, block, ← ih (by omega), ← hu]
      exact eq_sub_of_add_eq hs
  have orbit (m : ℕ) (hm : m ≤ q) : (value (m * K) : ZMod q) = (F^[m]) 0 := by
    induction m with
    | zero =>
      rw [Nat.zero_mul, Function.iterate_zero_apply]
      exact ZMod.natCast_self q
    | succ m ih =>
      have hmul : m*K+K ≤ q*K := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right K hm
      rw [Nat.succ_mul, run m K hmul, ih (by omega), Function.iterate_succ_apply']
  let m := minimalPeriod F (0 : ZMod q)
  have hm : 0 < m := minimalPeriod_pos_of_mem_periodicPts (hF.mem_periodicPts _)
  have hl : m ≤ q := by
    simpa only [ZMod.card] using (minimalPeriod_le_card (f := F) (x := (0 : ZMod q)))
  have hf : (F^[m]) 0 = 0 := isPeriodicPt_minimalPeriod F 0
  exact ⟨m, hm, hl, (ZMod.natCast_eq_zero_iff _ _).mp ((orbit m hl).trans hf)⟩

/-- An exact periodic schedule creates a later multiple of the starting prime. -/
theorem not_periodic_exponents (C : DyadicPrimeChain) {K : ℕ} (hK : 0 < K) :
    ¬ Function.Periodic C.exponent K := by
  intro hper
  obtain ⟨m, hm, _, hd⟩ := periodic_block_return C.value C.exponent
    (C.prime 0) (C.ne_two 0) hper (fun j _ => C.advance j)
  have hs : C.value 0 < C.value (m*K) := C.strictMono (Nat.mul_pos hm hK)
  exact hs.ne ((Nat.prime_dvd_prime_iff_eq (C.prime 0) (C.prime (m*K))).mp hd)

/-- A shifted schedule cannot be periodic either. -/
theorem not_eventually_periodic_exponents (C : DyadicPrimeChain) (i : ℕ) {K : ℕ}
    (hK : 0 < K) :
    ¬ Function.Periodic (fun j => C.exponent (i+j)) K :=
  not_periodic_exponents (C.shift i) hK

#print axioms DyadicPrimeChain.strictMono
#print axioms periodic_block_return
#print axioms not_periodic_exponents
#print axioms not_eventually_periodic_exponents

end Erdos1052Unary
