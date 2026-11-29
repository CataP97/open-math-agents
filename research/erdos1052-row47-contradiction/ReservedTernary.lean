import ExactAudit

/-! The seed and a large prime divisor of the seed reserve two of the
six ternary units in the residual row with numerator 34263. -/

namespace Erdos1052SingletonTerminals
open Finset

theorem reserve_four {R : Finset ℕ} {p : ℕ}
    (pp : p.Prime) (big : 20000 < p) (pm : p%3=2)
    (pr : ∀ r ∈ R, r.Prime ∧ 3 < r)
    (bal : (2^p+1)*(∏ r ∈ R,(r+1))=2^(p-15)*34263*(∏ r ∈ R,r)) :
    ∃ z ∈ R, 20000 < z ∧ (∑ r ∈ R.erase z,(r+1).factorization 3) ≤ 4 := by
  classical
  have dp : 0<2^p+1 := by positivity
  have ledger := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1.singleton_ledger (q:=47) (b:=6) dp (by decide : (47:ℕ).Prime) pr bal
  have odd := pp.odd_of_ne_two (by omega)
  obtain ⟨d,ed,dm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_quot_mod (z:=2) odd
  change 1+2^p=3*d at ed
  change d%3=p%3 at dm
  obtain ⟨z,zp,dz,zm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 d (dm.trans pm)
  have zs : z ∣ 2^p+1 := dz.trans ⟨3,by omega⟩
  have zh : z≠2 := by
    rintro rfl
    have even := dvd_pow_self 2 (by omega : p≠0)
    omega
  have z3 : 3 < z := by have := zp.two_le; omega
  have zbig := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1.seed_above pp odd zp z3 zs
  have zR : z ∈ R := by
    by_contra no
    have l := ledger z
    simp only [if_neg zh,if_neg (show z≠3 by omega),if_neg no,if_neg (show z≠47 by omega),
      Nat.add_zero] at l
    have live := zp.factorization_pos_of_dvd dp.ne' zs
    omega
  have no3 : 3∉R := fun h => (Nat.lt_irrefl 3) (pr 3 h).2
  have l := ledger 3
  norm_num [no3] at l
  have seed := Nat.prime_three.factorization_pos_of_dvd dp.ne'
    (show 3 ∣ 2^p+1 from ⟨d,by omega⟩)
  have successor := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero z)
    (show 3 ∣ z+1 by omega)
  change 0<(z+1).factorization 3 at successor
  have rest := Finset.sum_erase_add (f:=fun r : ℕ => (r+1).factorization 3) R zR
  exact ⟨z,zR,by omega,by omega⟩

end Erdos1052SingletonTerminals

#print axioms Erdos1052SingletonTerminals.reserve_four
