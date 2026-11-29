import Row47Implication
import IntegerPath
import CompleteProfiles

/-! The full 47-row contradiction, with separately audited arithmetic. -/

namespace Erdos1052Row47Paths

open Finset

theorem no_row47 {R : Finset ℕ} {p : ℕ}
    (pp : p.Prime) (big : 20000<p) (pm : p%3=2)
    (pr : ∀ r∈R,r.Prime ∧ 53≤r ∧ r∉excluded)
    (bal : (2^p+1)*(∏r∈R,(r+1))=2^(p-15)*34263*(∏r∈R,r)) : False :=
  row47_implication integer_checked complete_profiles pp big pm pr bal

end Erdos1052Row47Paths

#print axioms Erdos1052Row47Paths.no_row47
