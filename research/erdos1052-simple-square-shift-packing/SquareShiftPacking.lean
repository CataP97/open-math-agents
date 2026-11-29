import SquareShiftProducts
import Mathlib.Tactic.Ring

/-! The product of the recipients and donors leaves another odd factor. -/

namespace Erdos1052SquareShifts

open Finset

def shift (n q : ℕ) : ℕ := q ^ n.factorization q + 1

def Balance (n : ℕ) : Prop := (∏ q ∈ n.primeFactors, shift n q) = 2 * n

structure SupplySets (n : ℕ) (P D : Finset ℕ) : Prop where
  primeRecipient : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  simpleDonor : ∀ q ∈ D, q ∈ n.primeFactors ∧ q ≠ 2 ∧ n.factorization q = 1
  receives : ∀ p ∈ P, ∃ q ∈ D, p ^ 2 ∣ q + 1
  supplies : ∀ q ∈ D, ∃ p ∈ P, p ^ 2 ∣ q + 1

namespace SupplySets

variable {n : ℕ} {P D : Finset ℕ} (h : SupplySets n P D)

include h

theorem recipient_odd (p : ℕ) (hp : p ∈ P) : Odd p :=
  (h.primeRecipient p hp).1.odd_of_ne_two (h.primeRecipient p hp).2

theorem donor_prime (q : ℕ) (hq : q ∈ D) : q.Prime :=
  Nat.prime_of_mem_primeFactors (h.simpleDonor q hq).1

theorem donor_odd (q : ℕ) (hq : q ∈ D) : Odd q :=
  (h.donor_prime q hq).odd_of_ne_two (h.simpleDonor q hq).2.1

theorem recipient_supply_product :
    primeProduct P ^ 2 ∣ ∏ q ∈ D, halfShift q :=
  supplies_half_product (fun p hp => ⟨(h.primeRecipient p hp).1, h.recipient_odd p hp⟩)
    h.donor_odd h.receives

theorem donor_product_lower : 2 * primeProduct P ^ 2 - 1 ≤ primeProduct D :=
  supply_product_lower (fun p hp => ⟨(h.primeRecipient p hp).1, h.recipient_odd p hp⟩)
    h.donor_odd h.receives

private theorem half_product_dvd_shifts {T : Finset ℕ} (hsub : D ⊆ T) :
    (∏ q ∈ D, halfShift q) ∣ ∏ q ∈ T, shift n q := by
  refine (prod_dvd_prod_of_dvd halfShift (shift n) fun q hq => ?_).trans
    (prod_dvd_prod_of_subset D T (shift n) hsub)
  rw [shift, (h.simpleDonor q hq).2.2, pow_one, ← twice_halfShift (h.donor_odd q hq)]
  exact dvd_mul_left _ _

theorem recipient_product_dvd (hb : Balance n) : primeProduct P ^ 2 ∣ n := by
  have supply := h.recipient_supply_product.trans
    (h.half_product_dvd_shifts (fun q hq => (h.simpleDonor q hq).1))
  rw [hb] at supply
  exact (((product_coprime_two h.recipient_odd).pow_left 2).dvd_mul_left).mp supply

theorem donor_product_dvd : primeProduct D ∣ n :=
  prime_product_dvd h.donor_prime (fun q hq => Nat.dvd_of_mem_primeFactors (h.simpleDonor q hq).1)

theorem recipient_square_dvd (hb : Balance n) {p : ℕ} (hp : p ∈ P) : p ^ 2 ∣ n := by
  have d : p ^ 2 ∣ primeProduct P ^ 2 :=
    pow_dvd_pow_of_dvd (dvd_prod_of_mem (fun t : ℕ => t) hp) 2
  exact d.trans (h.recipient_product_dvd hb)

theorem recipient_donor_disjoint (hn : 0 < n) (hb : Balance n) : Disjoint P D := by
  apply disjoint_left.mpr
  intro p hp hpd
  have hp2 := ((h.primeRecipient p hp).1.pow_dvd_iff_le_factorization hn.ne').mp
    (h.recipient_square_dvd hb hp)
  rw [(h.simpleDonor p hpd).2.2] at hp2
  omega

private theorem combine_with_donors {A : ℕ} (hA : A ∣ n) (hA2 : A.Coprime 2)
    (hAD : A.Coprime (primeProduct D)) :
    2 ^ n.factorization 2 * A * primeProduct D ∣ n := by
  have h2 : Nat.Coprime (2 ^ n.factorization 2) (A * primeProduct D) :=
    ((hA2.symm).mul_right (product_coprime_two h.donor_odd).symm).pow_left _
  rw [mul_assoc]
  exact h2.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd n 2)
    (hAD.mul_dvd_of_dvd_of_dvd hA h.donor_product_dvd)

theorem packed_divisor (hn : 0 < n) (hb : Balance n) :
    2 ^ n.factorization 2 * primeProduct P ^ 2 * primeProduct D ∣ n := by
  apply h.combine_with_donors (h.recipient_product_dvd hb) ((product_coprime_two h.recipient_odd).pow_left 2)
  exact (products_coprime (fun p hp => (h.primeRecipient p hp).1)
    h.donor_prime (h.recipient_donor_disjoint hn hb)).pow_left _

private theorem donor_above_square {r q : ℕ} (hmin : ∀ p ∈ P, r ≤ p) (hq : q ∈ D) :
    2 * r ^ 2 ≤ q + 1 := by
  obtain ⟨p, hp, hd⟩ := h.supplies q hq
  have hb := twice_halfShift (h.donor_odd q hq)
  have d2 : 2 ∣ q + 1 := ⟨_, hb.symm⟩
  have dvd := ((h.recipient_odd p hp).pow.coprime_two_left).mul_dvd_of_dvd_of_dvd d2 hd
  exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (hmin p hp) 2)).trans
    (Nat.le_of_dvd (Nat.succ_pos q) dvd)

omit h in
private theorem square_half_odd {r : ℕ} (hr : Odd r) : Odd (halfShift (r ^ 2)) := by
  obtain ⟨j, hj⟩ := hr
  refine ⟨j * (j + 1), ?_⟩
  have he : r ^ 2 + 1 = 2 * (2 * (j * (j + 1)) + 1) := by rw [hj]; ring
  unfold halfShift
  rw [he]
  omega

omit h in
private theorem square_half_large {r : ℕ} (hr2 : 2 ≤ r) : r ≤ halfShift (r ^ 2) := by
  have h := Nat.mul_le_mul_left r hr2
  rw [← pow_two, mul_comm r 2] at h
  unfold halfShift
  omega

private theorem recipient_cube_case (hn : 0 < n) (hb : Balance n)
    {r : ℕ} (hr : r ∈ P) (hExp : 3 ≤ n.factorization r) :
    primeProduct P ^ 2 * r ∣ n := by
  classical
  have hErase : primeProduct (P.erase r) ^ 2 ∣ n :=
    squared_product_dvd (fun p hp => (h.primeRecipient p (mem_of_mem_erase hp)).1)
      (fun p hp => h.recipient_square_dvd hb (mem_of_mem_erase hp))
  have hCube : r ^ 3 ∣ n :=
    ((h.primeRecipient r hr).1.pow_dvd_iff_le_factorization hn.ne').mpr hExp
  have hCopr : (primeProduct (P.erase r) ^ 2).Coprime (r ^ 3) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.prod_left
    intro p hp
    exact (Nat.coprime_primes (h.primeRecipient p (mem_of_mem_erase hp)).1
      (h.primeRecipient r hr).1).mpr (ne_of_mem_erase hp)
  have result := hCopr.mul_dvd_of_dvd_of_dvd hErase hCube
  unfold primeProduct at *
  rw [← mul_prod_erase P (fun p : ℕ => p) hr]
  convert result using 1
  ring

private theorem square_half_case (hn : 0 < n) (hb : Balance n)
    {r : ℕ} (hr : r ∈ P) (hExp : n.factorization r = 2) :
    halfShift (r ^ 2) * primeProduct P ^ 2 ∣ n := by
  classical
  have hpr := (h.primeRecipient r hr).1
  have hrMem : r ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hpr, (dvd_pow_self r (by decide : (2 : ℕ) ≠ 0)).trans
      (h.recipient_square_dvd hb hr), hn.ne'⟩
  have hDonors : D ⊆ n.primeFactors.erase r := by
    intro q hq
    have hs := h.simpleDonor q hq
    refine mem_erase.mpr ⟨?_, hs.1⟩
    intro he
    subst q
    omega
  have hd : halfShift (r ^ 2) ∣ shift n r := by
    rw [shift, hExp, ← twice_halfShift (h.recipient_odd r hr).pow]
    exact dvd_mul_left _ _
  have hc : halfShift (r ^ 2) * primeProduct P ^ 2 ∣ 2 * n := by
    rw [← hb, ← mul_prod_erase n.primeFactors (shift n) hrMem]
    exact mul_dvd_mul hd (h.recipient_supply_product.trans (h.half_product_dvd_shifts hDonors))
  have hOdd := (square_half_odd (h.recipient_odd r hr)).coprime_two_right.mul_left
    ((product_coprime_two h.recipient_odd).pow_left 2)
  exact hOdd.dvd_mul_left.mp hc

/-- A smallest square recipient forces an extra odd factor at least as large as itself. -/
theorem extra_odd_divisor (hn : 0 < n) (hb : Balance n)
    {r : ℕ} (hr : r ∈ P) (hmin : ∀ p ∈ P, r ≤ p) :
    ∃ k : ℕ, r ≤ k ∧ Odd k ∧
      2 ^ n.factorization 2 * primeProduct P ^ 2 * primeProduct D * k ∣ n := by
  have hRep := (h.primeRecipient r hr).1
  have hRodd := h.recipient_odd r hr
  have hPow2 := (product_coprime_two h.recipient_odd).pow_left 2
  have hDisj := h.recipient_donor_disjoint hn hb
  have hPQ := (products_coprime (fun p hp => (h.primeRecipient p hp).1) h.donor_prime hDisj).pow_left 2
  by_cases hE : 3 ≤ n.factorization r
  · have hR2 := hRodd.coprime_two_right
    have hRD : r.Coprime (primeProduct D) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hRep (h.donor_prime q hq)).mpr
        (fun eq => disjoint_left.mp hDisj (eq ▸ hr) hq)
    have result := h.combine_with_donors (h.recipient_cube_case hn hb hr hE)
      (hPow2.mul_left hR2) (hPQ.mul_left hRD)
    exact ⟨r, le_rfl, hRodd, by simpa [mul_assoc, mul_left_comm, mul_comm] using result⟩
  · let k := halfShift (r ^ 2)
    have h2 := (hRep.pow_dvd_iff_le_factorization hn.ne').mp (h.recipient_square_dvd hb hr)
    have hExp : n.factorization r = 2 := by omega
    have hk : Odd k := square_half_odd hRodd
    have hkGe : r ≤ k := square_half_large hRep.two_le
    have hkD : k.Coprime (primeProduct D) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hbound := h.donor_above_square hmin hq
      have hhalf := twice_halfShift (show Odd (r ^ 2) from hRodd.pow)
      change 2 * k = r ^ 2 + 1 at hhalf
      have hkq : k < q := by
        have hrr := Nat.pow_le_pow_left hRep.two_le 2
        omega
      exact ((h.donor_prime q hq).coprime_iff_not_dvd.mpr
        (fun hd => (not_lt_of_ge (Nat.le_of_dvd (hRep.pos.trans_le hkGe) hd)) hkq)).symm
    have result := h.combine_with_donors (h.square_half_case hn hb hr hExp)
      (hk.coprime_two_right.mul_left hPow2) (hkD.mul_left hPQ)
    exact ⟨k, hkGe, hk, by simpa [mul_assoc, mul_left_comm, mul_comm] using result⟩

theorem packing_bound (hn : 0 < n) (hb : Balance n)
    {r : ℕ} (hr : r ∈ P) (hmin : ∀ p ∈ P, r ≤ p) :
    2 ^ n.factorization 2 * primeProduct P ^ 2 * (2 * primeProduct P ^ 2 - 1) * r ≤ n := by
  obtain ⟨k, hk, _, hd⟩ := h.extra_odd_divisor hn hb hr hmin
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ h.donor_product_lower) hk).trans
    (Nat.le_of_dvd hn hd)

end SupplySets

#print axioms Erdos1052SquareShifts.SupplySets.recipient_product_dvd
#print axioms Erdos1052SquareShifts.SupplySets.packed_divisor
#print axioms Erdos1052SquareShifts.SupplySets.extra_odd_divisor
#print axioms Erdos1052SquareShifts.SupplySets.packing_bound

end Erdos1052SquareShifts
