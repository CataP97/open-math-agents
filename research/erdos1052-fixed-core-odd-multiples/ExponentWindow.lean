import ExponentAntichain

/-! Explicit compositeness certificates for the first possible Mersenne chains. -/

namespace Erdos1052ExponentAntichain

open Finset

def divisorData : ℕ → ℕ × ℕ
  | 7 => (1, 11)
  | 11 => (0, 23)
  | 13 => (2, 181)
  | 17 => (1, 11)
  | 19 => (2, 5)
  | 23 => (0, 47)
  | 29 => (0, 233)
  | 31 => (1, 9241)
  | 37 => (0, 223)
  | 41 => (0, 13367)
  | 43 => (0, 431)
  | 47 => (0, 2351)
  | 53 => (0, 6361)
  | 59 => (0, 179951)
  | 61 => (1, 37)
  | 67 => (1, 11)
  | 71 => (0, 228479)
  | 73 => (0, 439)
  | 79 => (0, 2687)
  | 83 => (0, 167)
  | 89 => (1, 1823)
  | 97 => (0, 11447)
  | 101 => (0, 7432339208719)
  | 103 => (1, 541)
  | 107 => (1, 11)
  | 109 => (1, 743)
  | 113 => (0, 3391)
  | 127 => (1, 11)
  | _ => (0, 0)

def properDivisor (d n : ℕ) : Prop := 1 < d ∧ d < n ∧ d ∣ n

instance (d n : ℕ) : Decidable (properDivisor d n) := by
  unfold properDivisor
  infer_instance

def certificate (a : ℕ) : Prop :=
  let (kind, d) := divisorData (a + 1)
  if kind = 0 then properDivisor d (2 ^ (a + 1) - 1)
  else if kind = 1 then properDivisor d (2 ^ (a + 2) - 3)
  else ¬ (a + 3).Prime ∧ properDivisor d (2 ^ (a + 3) - 7)

instance (a : ℕ) : Decidable (certificate a) := by
  unfold certificate
  rcases divisorData (a + 1) with ⟨kind, d⟩
  dsimp only
  infer_instance

private theorem properDivisor_not_prime {d n : ℕ} (hd : properDivisor d n) :
    ¬ n.Prime := by
  unfold properDivisor at hd
  intro h
  rcases (Nat.dvd_prime h).mp hd.2.2 with h1 | h2
  · omega
  · omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem window_certificates :
    ∀ a : Fin 127, 5 ≤ a.val → (a.val + 1).Prime → certificate a.val := by
  decide +kernel

/-- Fixed-core witnesses at a in [5,126] rule out all proper odd multiples of a. -/
theorem no_proper_odd_multiple_through_126 {c C a b : ℕ} {S T : Finset ℕ}
    (hc : 0 < c) (ha : 5 ≤ a) (h126 : a ≤ 126) (hgt : a < b)
    (hS : OddSupport c S) (hT : OddSupport c T)
    (hA : Balance c C a S) (hB : Balance c C b T)
    (hMul : ∃ k : ℕ, Odd k ∧ b = a * k) : False := by
  obtain ⟨_, _, hp, hRoot, hNext, hElse⟩ :=
    odd_multiple_forces_chain hc ha hgt hS hT hA hB hMul
  have hCert := window_certificates ⟨a, by omega⟩ ha hp
  rcases hdata : divisorData (a + 1) with ⟨kind, d⟩
  simp only [certificate, hdata] at hCert
  have hPrime : ∀ p ∈ T \ S, p.Prime := fun p hp => (hT p (mem_sdiff.mp hp).1).1
  split at hCert
  · exact properDivisor_not_prime hCert (hPrime _ hRoot)
  · split at hCert
    · exact properDivisor_not_prime hCert (hPrime _ hNext)
    · have hAbsent : 2 ^ (a + 3) - 1 ∉ T \ S := by
        intro h
        have hPow : (2 ^ (a + 3) - 1 : ℕ) + 1 = 2 ^ (a + 3) :=
          Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
        exact hCert.1 (mersenne_exponent_prime (hPrime _ h) hPow)
      exact properDivisor_not_prime hCert.2 (hPrime _ (hElse hAbsent))

#print axioms Erdos1052ExponentAntichain.window_certificates
#print axioms Erdos1052ExponentAntichain.no_proper_odd_multiple_through_126

end Erdos1052ExponentAntichain
