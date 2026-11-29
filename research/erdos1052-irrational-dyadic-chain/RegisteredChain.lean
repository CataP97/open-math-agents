import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3
import BalanceBudget

/-! Extracting genuine dyadic edges from the exact stripped balance. -/

namespace Erdos1052Unary

open Finset
open OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3.StrippedForestTransfer

private theorem closed_support {a d k p q : ℕ} {T : Finset ℕ}
    (hT : ∀ t ∈ T, t.Prime ∧ t ≠ 2 ∧ ¬t ∣ d)
    (hbal : (2^a+1)*(∏ t ∈ T, (1+t)) = 2^(a+1-k)*d*(∏ t ∈ T, t))
    (hp : p ∈ T) (hq : q.Prime) (h2 : q ≠ 2) (hd : ¬ q ∣ d) (hdiv : q ∣ p+1) :
    q ∈ T := by
  have h : q ∣ 2^(a+1-k)*d*(∏ t ∈ T, t) := by
    rw [← hbal]
    apply dvd_mul_of_dvd_right _ (2^a+1)
    exact (show q ∣ 1+p by simpa [add_comm] using hdiv).trans
      (dvd_prod_of_mem (fun t : ℕ => 1+t) hp)
  rcases hq.dvd_mul.mp h with hL | hR
  · rcases hq.dvd_mul.mp hL with hL | hL
    · exact (h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hL))).elim
    · exact (hd hL).elim
  · obtain ⟨r, hr, hqr⟩ := (hq.prime.dvd_finsetProd_iff id).mp hR
    exact ((Nat.prime_dvd_prime_iff_eq hq (hT r hr).1).mp hqr).symm ▸ hr

/-- Every uncharged singleton-child edge is exactly a power-of-two affine edge. -/
theorem pure_unary_shape {a k r e p q : ℕ} {T : Finset ℕ}
    (hr : r.Prime) (hT : ∀ t ∈ T, t.Prime ∧ t ≠ 2 ∧ ¬t ∣ r^e)
    (hbal : (2^a+1)*(∏ t ∈ T, (1+t)) = 2^(a+1-k)*r^e*(∏ t ∈ T, t))
    (hp : p ∈ T) (hchildren : T.filter (fun t => t ∣ p + 1) = {q})
    (hfree : ¬ r ∣ p + 1) :
    ∃ u : ℕ, 0 < u ∧ p + 1 = 2^u * q := by
  have hqmem : q ∈ T.filter (fun t => t ∣ p+1) := by rw [hchildren]; simp
  obtain ⟨hqT, hqdiv⟩ := mem_filter.mp hqmem
  obtain ⟨hqp, hq2, _⟩ := hT q hqT
  have hpodd := Nat.odd_iff.mp ((hT p hp).1.odd_of_ne_two (hT p hp).2.1)
  have hp2 : 2 ∣ p + 1 := by omega
  have hsq : ¬ q^2 ∣ p+1 := by
    intro h
    apply support_square_not_dvd hT hqT (b := a+1-k)
    rw [← hbal]
    have hD : q^2 ∣ 1+p := by simpa [add_comm] using h
    exact dvd_mul_of_dvd_right (hD.trans (dvd_prod_of_mem (fun t : ℕ => 1+t) hp)) _
  have hfacq : (p+1).factorization q = 1 := by
    have hlo : 1 ≤ (p+1).factorization q :=
      hqp.factorization_pos_of_dvd (Nat.succ_ne_zero p) hqdiv
    have hhi : ¬ 2 ≤ (p+1).factorization q :=
      mt (hqp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr hsq
    omega
  have hsupp : (p+1).primeFactors = {2, q} := by
    ext t
    constructor
    · intro ht
      obtain ⟨hprime,hdiv,_⟩ := Nat.mem_primeFactors.mp ht
      by_cases ht2 : t=2
      · simp [ht2]
      · have htr : t ≠ r := by
          rintro rfl
          exact hfree hdiv
        have htd : ¬ t ∣ r^e := by
          intro h
          exact htr ((Nat.prime_dvd_prime_iff_eq hprime hr).mp (hprime.dvd_of_dvd_pow h))
        have htT := closed_support hT hbal hp hprime ht2 htd hdiv
        have htq : t ∈ ({q} : Finset ℕ) := hchildren ▸ mem_filter.mpr ⟨htT,hdiv⟩
        exact mem_insert_of_mem htq
    · intro ht
      rcases mem_insert.mp ht with rfl | ht
      · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hp2,Nat.succ_ne_zero p⟩
      · have htq := mem_singleton.mp ht
        subst t
        exact Nat.mem_primeFactors.mpr ⟨hqp,hqdiv,Nat.succ_ne_zero p⟩
  refine ⟨(p+1).factorization 2,
    Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) hp2, ?_⟩
  calc
    p+1 = ∏ t ∈ (p+1).primeFactors, t^(p+1).factorization t :=
      Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero p)
    _ = _ := by rw [hsupp, prod_pair hq2.symm, hfacq, pow_one]

#print axioms pure_unary_shape

end Erdos1052Unary
