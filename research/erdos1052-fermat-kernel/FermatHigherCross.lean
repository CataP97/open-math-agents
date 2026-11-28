import FermatHigherStrata
import FermatCrossSupply
import FermatNineOrder

/-! Cross-congruences for the selected high-index Fermat factors. -/

namespace Erdos1052FermatHigher

open Erdos1052Pocklington Erdos1052FermatCrossSupply Erdos1052FermatNine

set_option maxRecDepth 4096

private theorem base_valuation_of_residue {p q bits r : ℕ}
    (hp : p.Prime) (hq : 1 < q) (hBits : p-1 < 2^bits)
    (hR : modularPow (p^2) q bits (p-1) = r)
    (hNot : r % p^2 ≠ 1 % p^2) : (q^(p-1)-1).factorization p ≤ 1 := by
  apply base_valuation_le_one hp hq
  rw [pow_eq_of_modularPow hBits hR]
  intro h
  exact hNot (by simpa only [ZMod.val_natCast,ZMod.val_one_eq_one_mod] using congrArg ZMod.val h)

private theorem requires_two_power_of_residue {p q bits d k : ℕ}
    (hp : 2 < p) (hBits : d < 2^bits)
    (hR : modularPow p q bits d = p-1) (hDiv : 2^k ∣ d)
    {e : ℕ} (he : p ∣ q^e+1) : 2^k ∣ e := by
  apply cross_supply_requires_two_power hp hDiv _ he
  rw [pow_eq_of_modularPow hBits hR, Nat.cast_sub (by omega : 1 ≤ p),
    ZMod.natCast_self,Nat.cast_one,zero_sub]

theorem base_F30_pq : (1095981164658689^(640126220763137-1)-1).factorization 640126220763137 ≤ 1 :=
  base_valuation_of_residue prime_640126220763137 (by decide +kernel) (bits := 50)
    (by decide +kernel) (r := 218604834189403635215474250791) (by decide +kernel) (by decide +kernel)

theorem cross_F30_pq {e : ℕ} (h : 640126220763137 ∣ 1095981164658689^e+1) : 2^31 ∣ e :=
  requires_two_power_of_residue (by decide +kernel) (d := 320063110381568) (bits := 49)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) h

theorem base_F30_qp : (640126220763137^(1095981164658689-1)-1).factorization 1095981164658689 ≤ 1 :=
  base_valuation_of_residue prime_1095981164658689 (by decide +kernel) (bits := 50)
    (by decide +kernel) (r := 765243881997858467727442629121) (by decide +kernel) (by decide +kernel)

theorem cross_F30_qp {e : ℕ} (h : 1095981164658689 ∣ 640126220763137^e+1) : 2^32 ∣ e :=
  requires_two_power_of_residue (by decide +kernel) (d := 547990582329344) (bits := 49)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) h

#print axioms base_F30_pq
#print axioms cross_F30_pq
#print axioms base_F30_qp
#print axioms cross_F30_qp
theorem base_F36_pq : (2748779069441^(1033434552359452673-1)-1).factorization 1033434552359452673 ≤ 1 :=
  base_valuation_of_residue prime_1033434552359452673 (by decide +kernel) (bits := 60)
    (by decide +kernel) (r := 275819422599288488094170966345472186) (by decide +kernel) (by decide +kernel)

theorem cross_F36_pq {e : ℕ} (h : 1033434552359452673 ∣ 2748779069441^e+1) : 2^37 ∣ e :=
  requires_two_power_of_residue (by decide +kernel) (d := 516717276179726336) (bits := 59)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) h

theorem base_F36_qp : (1033434552359452673^(2748779069441-1)-1).factorization 2748779069441 ≤ 1 :=
  base_valuation_of_residue prime_2748779069441 (by decide +kernel) (bits := 42)
    (by decide +kernel) (r := 2548826686474320883899795) (by decide +kernel) (by decide +kernel)

theorem cross_F36_qp {e : ℕ} (h : 2748779069441 ∣ 1033434552359452673^e+1) : 2^38 ∣ e :=
  requires_two_power_of_residue (by decide +kernel) (d := 1374389534720) (bits := 41)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) h

#print axioms base_F36_pq
#print axioms cross_F36_pq
#print axioms base_F36_qp
#print axioms cross_F36_qp

end Erdos1052FermatHigher
