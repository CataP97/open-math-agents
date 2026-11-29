import FermatSevenHoles

/-! Small-prime half-period exclusions in two higher Fermat strata. -/

namespace Erdos1052FermatSeven

set_option maxRecDepth 4096

open Finset
open Erdos1052FermatSix (divisor_from_modular_certificate)
open private avoids_half_period from FermatSevenHoles

private theorem no_binary_phase {n r d : ℕ} {S : Finset ℕ} (h : Branch n S)
    (hd : 0<d) (hr : r.Prime) (hr2 : r≠2) (hNo : ¬r∣n) (hDiv : r∣2^d+1) :
    n.factorization 2%(2*d)≠d := by
  intro hEq
  have hUpper := Nat.mod_le (n.factorization 2) (2*d)
  have hPos : n.factorization 2≠0 := by omega
  have hN : 2∈n.primeFactors := by
    rwa [←Nat.support_factorization,Finsupp.mem_support_iff]
  exact avoids_half_period h hN hr hr2 hNo hDiv hEq

/-- These four half-periods are forbidden throughout the deep branch,
including when the seventh Fermat pair is absent. -/
theorem later_binary_half_periods {n : ℕ} {S : Finset ℕ} (h : Branch n S) :
    padicValNat 2 n%6656≠3328 ∧ padicValNat 2 n%18944≠9472 ∧
      padicValNat 2 n%6144≠3072 ∧ padicValNat 2 n%10240≠5120 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  have h13313 : Nat.Prime 13313 := by norm_num
  have h37889 : Nat.Prime 37889 := by norm_num
  have h12289 : Nat.Prime 12289 := by norm_num
  have h40961 : Nat.Prime 40961 := by norm_num
  refine ⟨?_,?_,?_,?_⟩
  · exact no_binary_phase (d:=3328) h (by decide) h13313 (by decide)
      (unavailable_small h h13313 (by decide) (by decide))
      (divisor_from_modular_certificate (bits:=14) (by decide +kernel) (by decide +kernel))
  · exact no_binary_phase (d:=9472) h (by decide) h37889 (by decide)
      (unavailable_residue_two h h37889 (by decide) (by decide) (by decide) (by decide))
      (divisor_from_modular_certificate (bits:=14) (by decide +kernel) (by decide +kernel))
  · exact no_binary_phase (d:=3072) h (by decide) h12289 (by decide)
      (unavailable_small h h12289 (by decide) (by decide))
      (divisor_from_modular_certificate (bits:=14) (by decide +kernel) (by decide +kernel))
  · exact no_binary_phase (d:=5120) h (by decide) h40961 (by decide)
      (unavailable_residue_two h h40961 (by decide) (by decide) (by decide) (by decide))
      (divisor_from_modular_certificate (bits:=14) (by decide +kernel) (by decide +kernel))

#print axioms later_binary_half_periods

end Erdos1052FermatSeven
