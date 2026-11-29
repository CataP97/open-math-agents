import WindowDemand

/-! A certificate for the full window built from one short-distance anchor per prime. -/

namespace Erdos396PowerShift

open Finset

theorem certificate_of_anchors {n w : ℕ} (wide : w < n)
    (anchors : ∀ p ∈ (n.descFactorial (w+1)).primeFactors,
      ∃ i ≤ w, ∃ e, p^e ∣ n-i ∧ w < p^e ∧
        (n-i).factorization p+i.factorial.factorization p+(w-i).factorial.factorization p ≤ 
        (n-i).centralBinom.factorization p+i.centralBinom.factorization p) :
    n.descFactorial (w+1) ∣ n.centralBinom := by
  have nonzero : n.descFactorial (w+1) ≠ 0 :=
    fun h => (by omega : ¬n < w+1) (Nat.descFactorial_eq_zero_iff_lt.mp h)
  apply (Nat.factorization_le_iff_dvd nonzero (Nat.centralBinom_ne_zero n)).mp
  intro p
  by_cases hp : p ∈ (n.descFactorial (w+1)).primeFactors
  · have pr := Nat.prime_of_mem_primeFactors hp
    obtain ⟨i,iw,e,anchor,short,paid⟩ := anchors p hp
    let levels := max (e+1) (n+n)
    have cut : e+1 ≤ levels := le_max_left _ _
    have po : n+n < p^levels :=
      (Nat.lt_pow_self (n:=n+n) pr.one_lt).trans_le
        (Nat.pow_le_pow_right pr.pos (le_max_right _ _))
    have ne : n-i+i=n := Nat.sub_add_cancel (iw.trans wide.le)
    have we : i+(w-i)=w := Nat.add_sub_of_le iw
    have hw : i+(w-i) < p^e := by omega
    have live : w-i < n-i := by omega
    have result := pay_window_prime (x:=n-i) (i:=i) (j:=w-i) pr live anchor hw cut
      (by simpa only [ne] using po) paid
    simpa only [ne,we] using result
  · have zero : (n.descFactorial (w+1)).factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hp)
    exact zero.trans_le (Nat.zero_le _)

/-- The shared factor two in the window ending at 13 uses a carry from the shift. -/
theorem shared_two_example :
    ((13:ℕ).descFactorial 4).factorization 2=3 ∧
    (12:ℕ).centralBinom.factorization 2=2 ∧
    (1:ℕ).centralBinom.factorization 2=1 ∧
    (13:ℕ).centralBinom.factorization 2=3 := by
  have demand := window_demand (x:=12) (i:=1) (j:=2) (e:=2) Nat.prime_two
    (by decide) (by decide) (by decide)
  change ((13:ℕ).descFactorial 4).factorization 2 =
    (12:ℕ).factorization 2+(1:ℕ).factorial.factorization 2+(2:ℕ).factorial.factorization 2 at demand
  rw [demand,central_valuation Nat.prime_two (levels:=5) (by decide : 12+12 < 2^5),
    central_valuation Nat.prime_two (levels:=2) (by decide : 1+1 < 2^2),
    central_valuation Nat.prime_two (levels:=5) (by decide : 13+13 < 2^5)]
  decide +kernel

end Erdos396PowerShift

#print axioms Erdos396PowerShift.certificate_of_anchors
#print axioms Erdos396PowerShift.shared_two_example
