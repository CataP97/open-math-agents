import CeilingAssignment

/-! A demand that needs two suppliers and a sharp upper-cap threshold. -/

namespace Erdos1052DonorAssignment

theorem two_suppliers_minimum_cap (B : ℕ) :
    (∃ x y : ℕ, 0 < x ∧ x ≤ B ∧ 0 < y ∧ y ≤ B ∧
      625 ∣ (1+2^x)*(1+3^y)) ↔ 10 ≤ B := by
  constructor
  · rintro ⟨x, y, _, hx, _, hy, h⟩
    by_contra! b
    have excluded : ∀ x y : Fin 10, ¬625 ∣ (1+2^x.val)*(1+3^y.val) :=
      by decide +kernel
    exact excluded ⟨x, hx.trans_lt b⟩ ⟨y, hy.trans_lt b⟩ h
  · intro B10
    exact ⟨10, 10, by decide, B10, by decide, B10, by decide +kernel⟩

theorem two_suppliers_exact_split :
    (1+2^10).factorization 5 = 2 ∧ (1+3^10).factorization 5 = 2 ∧
      5^4 ∣ (1+2^10)*(1+3^10) := by
  decide +kernel

end Erdos1052DonorAssignment

#print axioms Erdos1052DonorAssignment.two_suppliers_minimum_cap
#print axioms Erdos1052DonorAssignment.two_suppliers_exact_split
