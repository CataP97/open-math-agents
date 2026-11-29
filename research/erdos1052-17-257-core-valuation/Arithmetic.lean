import Certificates

/-! Extract simultaneous divisibility and binary-exponent conditions. -/

namespace Erdos1052CoreVeto

private theorem even_of_no_three {z e : ℕ} (hz : (z:ZMod 3) = -1)
    (h : ¬3∣1+z^e) : Even e := by
  by_contra he
  have hOdd := Nat.not_even_iff_odd.mp he
  apply h
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simp [hz,hOdd.neg_one_pow]

private theorem doubling_divisor {e d : ℕ} (h : d∣e) (hVeto : e%(2*d)≠d) :
    2*d∣e := by
  obtain ⟨v,hv⟩ := h
  have hvEven : 2∣v := by
    by_contra hBad
    rw [Nat.dvd_iff_mod_eq_zero] at hBad
    have hvMod : v%2=1 := by omega
    apply hVeto
    rw [hv,Nat.mul_comm 2 d,Nat.mul_mod_mul_left,hvMod]
    simp
  obtain ⟨w,hw⟩ := hvEven
  exact ⟨w,by rw [hv,hw]; ring⟩

theorem core_divisible_17 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) (hFive : 5∣n)
    (hNoThree : ¬3∣1+17^n.factorization 17) : 256∣n.factorization 17 := by
  have h2 := even_iff_two_dvd.mp (even_of_no_three (by reduce_mod_char : (17:ZMod 3)=-1) hNoThree)
  have h4 := doubling_divisor h2 (core_17_2 hn hRep hFive)
  have h8 := doubling_divisor h4 (core_17_4 hn hRep)
  have h16 := doubling_divisor h8 (core_17_8 hn hRep)
  have h32 := doubling_divisor h16 (core_17_16 hn hRep hFive)
  have h64 := doubling_divisor h32 (core_17_32 hn hRep hFive)
  have h128 := doubling_divisor h64 (core_17_64 hn hRep hFive)
  exact doubling_divisor h128 (core_17_128 hn hRep)

theorem core_divisible_257 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (hFive : 5∣n)
    (hNoThree : ¬3∣1+257^n.factorization 257) : 1024∣n.factorization 257 := by
  have h2 := even_iff_two_dvd.mp (even_of_no_three (by reduce_mod_char : (257:ZMod 3)=-1) hNoThree)
  have h4 := doubling_divisor h2 (core_257_2 hn hRep)
  have h8 := doubling_divisor h4 (core_257_4 hn hRep)
  have h16 := doubling_divisor h8 (core_257_8 hn hRep)
  have h32 := doubling_divisor h16 (core_257_16 hn hRep)
  have h64 := doubling_divisor h32 (core_257_32 hn hRep)
  have h128 := doubling_divisor h64 (core_257_64 hn hRep hFive)
  have h256 := doubling_divisor h128 (core_257_128 hn hRep hFive)
  have h512 := doubling_divisor h256 (core_257_256 hn hRep hFive)
  exact doubling_divisor h512 (core_257_512 hn hRep hFive)

theorem binary_no_three_17 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17)
    (ha : padicValNat 2 n%8=4) : ¬3∣padicValNat 2 n := by
  intro h
  rw [Nat.dvd_iff_mod_eq_zero] at h
  exact binary_17_12 hn hRep (by omega)

theorem binary_no_three_257 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (ha : padicValNat 2 n%16=8) : ¬3∣padicValNat 2 n := by
  intro h
  rw [Nat.dvd_iff_mod_eq_zero] at h
  exact binary_257_24 hn hRep (by omega)

#print axioms Erdos1052CoreVeto.core_divisible_17
#print axioms Erdos1052CoreVeto.core_divisible_257
#print axioms Erdos1052CoreVeto.binary_no_three_17
#print axioms Erdos1052CoreVeto.binary_no_three_257

end Erdos1052CoreVeto
