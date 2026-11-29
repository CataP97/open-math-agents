import WitnessCertificate

/-! One prime obstructs extending the published width-seventeen endpoint. -/

namespace Erdos396Witness

theorem largest_endpoint_fails_next :
    ¬ (20021368432952099 : ℕ).descFactorial 18 ∣ (20021368432952099 : ℕ).centralBinom := by
  intro dvd
  have d : (39679 : ℕ)^1 ∣ (20021368432952099 : ℕ).descFactorial 18 := by decide +kernel
  have goal : 1 ≤ carryCount 39679 20021368432952099 4 :=
    (power_dvd_central_iff (by decide) (by norm_num) (by decide)).mp (d.trans dvd)
  exact (show ¬ 1 ≤ carryCount 39679 20021368432952099 4 by decide +kernel) goal

end Erdos396Witness

#print axioms Erdos396Witness.largest_endpoint_fails_next
