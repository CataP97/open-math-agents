import Mathlib.Tactic

/-! Short supplier exclusions tighten the charge at a few specified primes. -/

namespace Erdos1052SingletonTerminals

lemma even_multiplier {r i : ℕ} (rp : r.Prime) (ip : i.Prime)
    (r3 : 3 < r) (i3 : 3 < i) (div : r ∣ i+1) :
    ∃ m, 2 ≤ m ∧ 2 ∣ m ∧ i+1=r*m := by
  obtain ⟨m,eq⟩ := div
  obtain ⟨j,hj⟩ := ip.odd_of_ne_two (by omega)
  have i2 : 2 ∣ i+1 := ⟨j+1,by omega⟩
  have d2 : 2 ∣ m := ((Nat.coprime_primes Nat.prime_two rp).mpr (by omega)).dvd_of_dvd_mul_left
    (by rwa [←eq])
  refine ⟨m,?_,d2,eq⟩
  have nz : m≠0 := by intro zero; simp [zero] at eq
  obtain ⟨c,eqm⟩ := d2
  omega

lemma special_multiplier {r i : ℕ} (rp : r.Prime) (ip : i.Prime)
    (r3 : 3 < r) (i3 : 3 < i) (div : r ∣ i+1)
    (spec : r∈({53,71,107,191,281} : Finset ℕ)) :
    4*r ≤ i+1 := by
  obtain ⟨m,m2,even,eq⟩ := even_multiplier rp ip r3 i3 div
  have ne : m≠2 := by
    intro m_eq
    subst m
    have val : i=2*r-1 := by omega
    subst i
    simp only [Finset.mem_insert,Finset.mem_singleton] at spec
    rcases spec with h|h|h|h|h <;> subst r <;> norm_num at ip
  have m4 : 4 ≤ m := by obtain ⟨c,m_eq⟩ := even; omega
  rw [eq,Nat.mul_comm 4]
  exact Nat.mul_le_mul_left r m4

lemma paid47_range {r : ℕ} (pr : r.Prime) (lo : 300 < r) (div : 47 ∣ r+1) :
    375 ≤ r := by
  have prime47 : Nat.Prime 47 := by decide
  obtain ⟨m,m2,even,e⟩ := even_multiplier prime47 pr (by decide) (by omega) div
  obtain ⟨j,hj⟩ := even
  omega

end Erdos1052SingletonTerminals

#print axioms Erdos1052SingletonTerminals.even_multiplier
#print axioms Erdos1052SingletonTerminals.special_multiplier
#print axioms Erdos1052SingletonTerminals.paid47_range
