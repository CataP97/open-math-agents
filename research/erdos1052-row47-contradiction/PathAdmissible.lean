import PathPotential

namespace Erdos1052Row47Paths

open Finset

abbrev excluded : Finset ℕ := {7,17,23,31,47,67,83,331,661}

set_option maxRecDepth 12000 in
private theorem even_multiplier_table : ∀ m : Fin 94, 2 ≤ m.val → m.val%2=0 →
    ordCompl[2] m.val ∣ 81 ∨ ∃ t : Fin 47, 3<t.val ∧ t.val.Prime ∧ t.val∣m.val := by
  decide +kernel

theorem admissible_edge {r i b : ℕ} (rp : r.Prime) (ip : i.Prime)
    (r3 : 3 < r) (i3 : 3 < i) (clear : i ∉ excluded) (div : r ∣ i+1)
    (source : ∀ t : ℕ, t.Prime → 3<t → t∣i+1 → 47≤t)
    (budget : i<20000 → (i+1).factorization 3 ≤ b) :
    2*r ≤ i+1 ∧ (94*r ≤ i+1 ∨ ∃ m∈multipliers b r, i=m*r-1) := by
  obtain ⟨m,eq⟩ := div
  have ro := Nat.odd_iff.mp (rp.odd_of_ne_two (by omega))
  have io := Nat.odd_iff.mp (ip.odd_of_ne_two (by omega))
  have even : m%2=0 := by
    have h : (i+1)%2=(r*m)%2 := congrArg (· % 2) eq
    rw [Nat.mul_mod,ro,one_mul,Nat.mod_mod] at h
    omega
  have m2 : 2 ≤ m := by
    have m0 : m≠0 := by intro h; simp [h] at eq
    omega
  have eq' : i+1=m*r := eq.trans (Nat.mul_comm _ _)
  refine ⟨eq' ▸ Nat.mul_le_mul_right r m2,?_⟩
  by_cases hm : 94≤m
  · exact Or.inl (eq' ▸ Nat.mul_le_mul_right r hm)
  right
  have small : m<94 := by omega
  have odd : ordCompl[2] m ∣ 81 := by
    rcases even_multiplier_table ⟨m,small⟩ m2 even with odd | ⟨t,t3,tp,tm⟩
    · exact odd
    · have big := source t.val tp t3 (tm.trans (show m∣i+1 from ⟨r,eq'⟩))
      exact (Nat.not_le_of_lt t.isLt big).elim
  have form : i=m*r-1 := by omega
  refine ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨m2,small⟩,even,odd,?_⟩,form⟩
  rw [←form]
  refine ⟨ip,?_,clear⟩
  by_cases ibig : 20000 ≤ i
  · exact Or.inr ibig
  left
  change ordCompl[2] m ∣ 3^4 at odd
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp odd
  have k3 : (ordCompl[2] m).factorization 3 = k := by
    rw [hk,Nat.factorization_pow_self Nat.prime_three]
  have inc := (Nat.factorization_le_iff_dvd (Nat.ne_of_gt (by omega : 0<m))
    (Nat.succ_ne_zero i)).mpr (show m∣i+1 from ⟨r,eq'⟩) 3
  rw [Nat.factorization_ordCompl,Finsupp.erase_ne (by decide : (3:ℕ)≠2)] at k3
  have kb := inc.trans (budget (by omega))
  rw [hk]
  exact pow_dvd_pow 3 (k3 ▸ kb)

end Erdos1052Row47Paths

#print axioms Erdos1052Row47Paths.admissible_edge
