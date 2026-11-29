import CutCertificates

/-! Computed factor certificates for depths 10 through 18. -/

namespace Erdos1052WindowSupport

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private def depth10 : List CutWitness := [
  .composite 3, .composite 17, .composite 5, .composite 3, .composite 7, .blocked 5,
  .composite 3, .composite 5, .blocked 13, .composite 3, .composite 13, .composite 7,
  .composite 3, .composite 53, .composite 31, .composite 3, .composite 37, .composite 5,
  .composite 3, .blocked 3, .composite 41, .composite 3, .composite 5, .composite 13,
  .composite 3, .composite 7, .composite 11, .composite 3, .blocked 3, .blocked 31,
  .composite 3, .blocked 3, .composite 5, .composite 3, .composite 43, .composite 17,
  .composite 3, .composite 5
]
theorem depth10_prime_lower {p : ℕ}
    (prime : p.Prime) (placed : (2:ℕ)^(10+1) ∣ p-1)
    (blocked : ∀ q ∈ blockedPrimes, ¬ q ∣ (p+1)/2) : 79873 ≤ p :=
  checked_cut_lower (k:=10) depth10 (by decide +kernel) prime placed blocked

private def depth11 : List CutWitness := [
  .composite 17, .composite 3, .blocked 5, .composite 5, .composite 3, .composite 7,
  .composite 53, .composite 3, .composite 5, .blocked 3, .composite 3, .composite 13,
  .composite 7, .composite 3, .blocked 31, .blocked 3, .composite 3, .composite 17,
  .composite 5, .composite 3, .blocked 41, .composite 97, .composite 3, .composite 5,
  .composite 13, .composite 3, .composite 7, .blocked 3, .composite 3, .composite 11,
  .composite 19, .composite 3, .composite 29, .composite 5, .composite 3, .blocked 17,
  .blocked 3, .composite 3, .composite 5, .blocked 3, .composite 3, .composite 71,
  .blocked 3, .composite 3, .blocked 23, .blocked 3, .composite 3, .composite 7,
  .composite 5, .composite 3, .composite 13, .composite 11, .composite 3, .composite 5,
  .composite 7, .composite 3, .composite 23, .composite 353, .composite 3, .composite 53,
  .blocked 3, .composite 3, .composite 11, .composite 5, .composite 3, .blocked 29,
  .composite 47, .composite 3, .composite 5, .blocked 3, .composite 3, .composite 41,
  .composite 103, .composite 3, .blocked 7, .composite 7, .composite 3, .blocked 5,
  .composite 5, .composite 3, .blocked 19, .composite 43, .composite 3, .composite 5,
  .composite 11, .composite 3, .composite 461, .composite 19, .composite 3, .composite 7,
  .composite 29, .composite 3, .blocked 5, .composite 5, .composite 3, .composite 11,
  .composite 7, .composite 3, .composite 5, .composite 149, .composite 3, .blocked 13,
  .composite 13, .composite 3, .blocked 359, .composite 509, .composite 3, .composite 277,
  .composite 5, .composite 3, .composite 7, .composite 79, .composite 3, .composite 5,
  .blocked 3, .composite 3, .composite 113, .composite 7, .composite 3, .composite 17,
  .blocked 3, .composite 3, .composite 127, .composite 5, .composite 3, .composite 19,
  .blocked 3, .composite 3, .composite 5, .composite 647, .composite 3, .composite 7,
  .composite 89, .composite 3, .composite 379, .blocked 3, .composite 3, .composite 37,
  .composite 5, .composite 3, .blocked 13, .composite 13, .composite 3, .composite 5,
  .composite 19, .composite 3, .composite 31, .composite 347, .composite 3, .composite 463,
  .composite 11, .composite 3, .composite 7, .composite 5, .composite 3
]
theorem depth11_prime_lower {p : ℕ}
    (prime : p.Prime) (placed : (2:ℕ)^(11+1) ∣ p-1)
    (blocked : ∀ q ∈ blockedPrimes, ¬ q ∣ (p+1)/2) : 638977 ≤ p :=
  checked_cut_lower (k:=11) depth11 (by decide +kernel) prime placed blocked

private def depth12 : List CutWitness := [
  .composite 3, .composite 5, .composite 7, .composite 3, .blocked 3, .composite 13,
  .composite 3, .blocked 3, .composite 17, .composite 3, .composite 97, .composite 5,
  .composite 3, .blocked 3, .composite 11, .composite 3, .composite 5, .blocked 17,
  .composite 3, .blocked 3, .composite 71, .composite 3, .blocked 3, .composite 7,
  .composite 3, .composite 11, .composite 5, .composite 3, .composite 353, .composite 53,
  .composite 3, .composite 5, .blocked 29, .composite 3, .blocked 3, .composite 41,
  .composite 3, .composite 7, .blocked 5, .composite 3, .composite 43, .composite 5,
  .composite 3, .composite 19, .composite 7, .composite 3, .composite 5, .composite 11,
  .composite 3, .composite 149, .blocked 13, .composite 3, .composite 509, .composite 277,
  .composite 3, .composite 79, .composite 5, .composite 3, .composite 7, .composite 17,
  .composite 3, .composite 5, .composite 19, .composite 3, .composite 647, .composite 7,
  .composite 3, .blocked 3, .composite 37, .composite 3, .composite 13, .composite 5,
  .composite 3, .composite 347, .composite 463, .composite 3, .composite 5
]
theorem depth12_prime_lower {p : ℕ}
    (prime : p.Prime) (placed : (2:ℕ)^(12+1) ∣ p-1)
    (blocked : ∀ q ∈ blockedPrimes, ¬ q ∣ (p+1)/2) : 638977 ≤ p :=
  checked_cut_lower (k:=12) depth12 (by decide +kernel) prime placed blocked

private def depth13 : List CutWitness := [
  .composite 5, .composite 3, .composite 13, .blocked 3, .composite 3, .composite 5,
  .blocked 3, .composite 3, .blocked 17, .blocked 3, .composite 3, .composite 7,
  .composite 11, .composite 3, .composite 53, .composite 5, .composite 3, .composite 41,
  .composite 7, .composite 3, .composite 5, .composite 19, .composite 3, .composite 11,
  .composite 149, .composite 3, .composite 277, .composite 79, .composite 3, .composite 17,
  .composite 5, .composite 3, .composite 7, .blocked 3, .composite 3, .composite 5,
  .composite 347, .composite 3
]
theorem depth13_prime_lower {p : ℕ}
    (prime : p.Prime) (placed : (2:ℕ)^(13+1) ∣ p-1)
    (blocked : ∀ q ∈ blockedPrimes, ¬ q ∣ (p+1)/2) : 638977 ≤ p :=
  checked_cut_lower (k:=13) depth13 (by decide +kernel) prime placed blocked

private def depth14 : List CutWitness := [
  .composite 3, .blocked 3, .composite 5, .composite 3, .blocked 3, .composite 7,
  .composite 3, .composite 5, .composite 41, .composite 3, .composite 19, .composite 11,
  .composite 3, .composite 79, .composite 17, .composite 3, .blocked 3, .composite 5,
  .composite 3, .composite 7, .composite 13, .composite 3, .composite 5, .blocked 11,
  .composite 3, .composite 47, .composite 7, .composite 3, .composite 359, .composite 19,
  .composite 3, .composite 17, .composite 5, .composite 3, .blocked 3, .blocked 5,
  .composite 3, .composite 5, .composite 101, .composite 3, .composite 7, .blocked 13,
  .composite 3, .composite 29, .composite 11, .composite 3, .composite 13, .composite 5,
  .composite 3, .composite 41, .composite 167, .composite 3, .composite 5, .blocked 7,
  .composite 3, .composite 11, .composite 113, .composite 3, .composite 263, .composite 13,
  .composite 3, .composite 7, .composite 5, .composite 3, .composite 73, .composite 17,
  .composite 3, .composite 5, .composite 7, .composite 3, .composite 313, .composite 61,
  .composite 3, .blocked 3, .composite 971, .composite 3, .composite 1229, .composite 5,
  .composite 3, .composite 131, .blocked 5, .composite 3, .composite 5
]
theorem depth14_prime_lower {p : ℕ}
    (prime : p.Prime) (placed : (2:ℕ)^(14+1) ∣ p-1)
    (blocked : ∀ q ∈ blockedPrimes, ¬ q ∣ (p+1)/2) : 2752513 ≤ p :=
  checked_cut_lower (k:=14) depth14 (by decide +kernel) prime placed blocked

private def depth15 : List CutWitness := [
  .blocked 3, .composite 3, .composite 7, .composite 5, .composite 3, .composite 11,
  .composite 79, .composite 3, .composite 5, .composite 7, .composite 3, .blocked 11,
  .composite 47, .composite 3, .composite 19, .composite 17, .composite 3, .blocked 5,
  .composite 5, .composite 3, .blocked 13, .composite 29, .composite 3, .composite 5,
  .composite 41, .composite 3, .blocked 7, .composite 11, .composite 3, .composite 13,
  .composite 7, .composite 3, .composite 17, .composite 5, .composite 3, .composite 61,
  .blocked 3, .composite 3, .composite 5, .composite 131, .composite 3
]
theorem depth15_prime_lower {p : ℕ}
    (prime : p.Prime) (placed : (2:ℕ)^(15+1) ∣ p-1)
    (blocked : ∀ q ∈ blockedPrimes, ¬ q ∣ (p+1)/2) : 2752513 ≤ p :=
  checked_cut_lower (k:=15) depth15 (by decide +kernel) prime placed blocked

private def depth16 : List CutWitness := [
  .composite 3, .composite 5, .composite 11, .composite 3, .composite 7, .blocked 11,
  .composite 3, .composite 17, .blocked 5, .composite 3, .composite 29, .composite 5,
  .composite 3, .composite 11, .composite 13, .composite 3, .composite 5, .composite 61,
  .composite 3, .composite 131
]
theorem depth16_prime_lower {p : ℕ}
    (prime : p.Prime) (placed : (2:ℕ)^(16+1) ∣ p-1)
    (blocked : ∀ q ∈ blockedPrimes, ¬ q ∣ (p+1)/2) : 2752513 ≤ p :=
  checked_cut_lower (k:=16) depth16 (by decide +kernel) prime placed blocked

private def depth17 : List CutWitness := [
  .composite 5, .composite 3, .blocked 11, .composite 17, .composite 3, .composite 5,
  .composite 11, .composite 3, .composite 61, .composite 131, .composite 3, .composite 727,
  .composite 7, .composite 3, .composite 47, .composite 5, .composite 3, .composite 11,
  .composite 277, .composite 3, .composite 5, .blocked 3, .composite 3, .composite 347,
  .composite 2141, .composite 3, .composite 7, .blocked 3, .composite 3, .composite 23,
  .composite 5, .composite 3, .blocked 7, .composite 7, .composite 3, .composite 5,
  .composite 19, .composite 3, .blocked 37, .composite 11, .composite 3, .composite 59,
  .blocked 3, .composite 3, .composite 367, .composite 5, .composite 3, .composite 7,
  .composite 29, .composite 3, .composite 5, .blocked 3, .composite 3, .blocked 7,
  .composite 7, .composite 3, .blocked 5, .composite 31, .composite 3, .composite 173,
  .composite 5, .composite 3
]
theorem depth17_prime_lower {p : ℕ}
    (prime : p.Prime) (placed : (2:ℕ)^(17+1) ∣ p-1)
    (blocked : ∀ q ∈ blockedPrimes, ¬ q ∣ (p+1)/2) : 16515073 ≤ p :=
  checked_cut_lower (k:=17) depth17 (by decide +kernel) prime placed blocked

private def depth18 : List CutWitness := [
  .composite 3, .composite 17, .composite 5, .composite 3, .composite 131, .composite 727,
  .composite 3, .composite 5, .composite 11, .composite 3, .blocked 3, .composite 347,
  .composite 3, .blocked 3, .composite 23, .composite 3, .composite 7, .composite 5,
  .composite 3, .composite 11, .composite 59, .composite 3, .composite 5, .composite 7,
  .composite 3, .blocked 3, .blocked 7, .composite 3, .composite 31, .composite 173,
  .composite 3, .composite 97, .composite 5, .composite 3, .composite 61, .composite 17,
  .composite 3, .composite 5, .composite 29, .composite 3, .blocked 3, .composite 11,
  .composite 3, .blocked 3, .composite 7, .composite 3, .composite 19, .composite 5,
  .composite 3, .blocked 3, .composite 283, .composite 3, .composite 5
]
theorem depth18_prime_lower {p : ℕ}
    (prime : p.Prime) (placed : (2:ℕ)^(18+1) ∣ p-1)
    (blocked : ∀ q ∈ blockedPrimes, ¬ q ∣ (p+1)/2) : 28311553 ≤ p :=
  checked_cut_lower (k:=18) depth18 (by decide +kernel) prime placed blocked

end Erdos1052WindowSupport

#print axioms Erdos1052WindowSupport.depth10_prime_lower
#print axioms Erdos1052WindowSupport.depth11_prime_lower
#print axioms Erdos1052WindowSupport.depth12_prime_lower
#print axioms Erdos1052WindowSupport.depth13_prime_lower
#print axioms Erdos1052WindowSupport.depth14_prime_lower
#print axioms Erdos1052WindowSupport.depth15_prime_lower
#print axioms Erdos1052WindowSupport.depth16_prime_lower
#print axioms Erdos1052WindowSupport.depth17_prime_lower
#print axioms Erdos1052WindowSupport.depth18_prime_lower
