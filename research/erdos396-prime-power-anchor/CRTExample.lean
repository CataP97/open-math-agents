import ResidueCertificate

/-! The first of the eight optimized width-19 progressions pays all four chosen primes. -/

namespace Erdos396PowerShift

open Finset Erdos396Witness

private theorem shift_class {m r i u a : ℕ} (ir : i ≤ r) (div : m ∣ u)
    (initial : r-i ≡ a [MOD m]) (t : ℕ) :
    r+u*t-i ≡ a [MOD m] := by
  have plus : u*t ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (div.mul_right t)
  rw [show r+u*t-i=r-i+u*t by omega]
  simpa only [Nat.add_zero] using initial.add plus

theorem first_crt_class (t : ℕ) :
    let n := 3868270060896239+7742895390720000*t
    ∀ p ∈ ({2,3,5,7}:Finset ℕ),
      (n.descFactorial 19).factorization p ≤ n.centralBinom.factorization p := by
  dsimp only
  intro p hp
  let n := 3868270060896239+7742895390720000*t
  change (n.descFactorial 19).factorization p ≤ n.centralBinom.factorization p
  have large : 3868270060896239 ≤ n := Nat.le_add_right _ _
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · have n_eq : n-15+15=n := Nat.sub_add_cancel (by omega)
    have res : n-15 ≡ 2^(5+13)-2^5 [MOD 2^(5+13)] :=
      shift_class (r:=3868270060896239) (i:=15) (u:=7742895390720000)
        (by decide) (by decide) (by decide) t
    have budget : 5+(15:ℕ).factorial.factorization 2+(3:ℕ).factorial.factorization 2 ≤
        13+(15:ℕ).centralBinom.factorization 2 := by
      rw [central_valuation (by decide : Nat.Prime 2) (levels:=5)
        (by decide : 15+15<2^5)]
      decide +kernel
    have demand := prime_paid_by_residue (x:=n-15) (i:=15) (j:=3) (e:=5) (k:=13)
      (by decide : Nat.Prime 2) (by omega) (by decide) (by decide) res budget
    simpa only [n_eq] using demand
  · have n_eq : n-14+14=n := Nat.sub_add_cancel (by omega)
    have res : n-14 ≡ 3^(3+6)-3^3 [MOD 3^(3+6)] :=
      shift_class (r:=3868270060896239) (i:=14) (u:=7742895390720000)
        (by decide) (by decide) (by decide) t
    have budget : 3+(14:ℕ).factorial.factorization 3+(4:ℕ).factorial.factorization 3 ≤
        6+(14:ℕ).centralBinom.factorization 3 := by
      rw [central_valuation (by decide : Nat.Prime 3) (levels:=4)
        (by decide : 14+14<3^4)]
      decide +kernel
    have demand := prime_paid_by_residue (x:=n-14) (i:=14) (j:=4) (e:=3) (k:=6)
      (by decide : Nat.Prime 3) (by omega) (by decide) (by decide) res budget
    simpa only [n_eq] using demand
  · have n_eq : n-14+14=n := Nat.sub_add_cancel (by omega)
    have res : n-14 ≡ 5^(2+2)-5^2 [MOD 5^(2+2)] :=
      shift_class (r:=3868270060896239) (i:=14) (u:=7742895390720000)
        (by decide) (by decide) (by decide) t
    have budget : 2+(14:ℕ).factorial.factorization 5+(4:ℕ).factorial.factorization 5 ≤
        2+(14:ℕ).centralBinom.factorization 5 := by
      rw [central_valuation (by decide : Nat.Prime 5) (levels:=3)
        (by decide : 14+14<5^3)]
      decide +kernel
    have demand := prime_paid_by_residue (x:=n-14) (i:=14) (j:=4) (e:=2) (k:=2)
      (by decide : Nat.Prime 5) (by omega) (by decide) (by decide) res budget
    simpa only [n_eq] using demand
  · have n_eq : n-5+5=n := Nat.sub_add_cancel (by omega)
    have res : n-5 ≡ 7^(2+2)-7^2 [MOD 7^(2+2)] :=
      shift_class (r:=3868270060896239) (i:=5) (u:=7742895390720000)
        (by decide) (by decide) (by decide) t
    have budget : 2+(5:ℕ).factorial.factorization 7+(13:ℕ).factorial.factorization 7 ≤
        2+(5:ℕ).centralBinom.factorization 7 := by
      rw [central_valuation (by decide : Nat.Prime 7) (levels:=2)
        (by decide : 5+5<7^2)]
      decide +kernel
    have demand := prime_paid_by_residue (x:=n-5) (i:=5) (j:=13) (e:=2) (k:=2)
      (by decide : Nat.Prime 7) (by omega) (by decide) (by decide) res budget
    simpa only [n_eq] using demand

end Erdos396PowerShift

#print axioms Erdos396PowerShift.first_crt_class
