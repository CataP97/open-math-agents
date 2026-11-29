import FermatSixBalance

/-! Fresh residue-two binary layers are too large to fill the thin kernel. -/

namespace Erdos1052FermatSix

open Finset
open Erdos1052SeedAmplification (seed seed_dvd_next primitive_prime)
open private factor_support from FermatSixBalance

private theorem Q_dvd_initial : Q ∣ (2:ℕ)^64+1 := by decide +kernel

private theorem initial_even : Even ((2:ℕ)^64) := by decide +kernel

private theorem initial_mod3 : (2:ℕ)^64%3=1 := by decide +kernel

/-- These residue-two layer witnesses include the initial prime and all are
at least as large as that prime. -/
theorem large_binary_witnesses (k : ℕ) :
    ∃ U : Finset ℕ, U.card=k+1 ∧
      ∀ r ∈ U, r.Prime ∧ r%3=2 ∧ Q≤r ∧ r ∣ seed (2^64) Q k := by
  induction k with
  | zero =>
    refine ⟨{Q},by simp,?_⟩
    intro r hr
    obtain rfl := Finset.mem_singleton.mp hr
    exact ⟨primeQ,by decide,le_rfl,by simpa only [seed,pow_zero,pow_one] using Q_dvd_initial⟩
  | succ k ih =>
    obtain ⟨U,hcard,hU⟩ := ih
    obtain ⟨r,hr,hr3,hnew,hold,hord⟩ := primitive_prime initial_even initial_mod3
      primeQ (by decide) (by decide) Q_dvd_initial k
    have hrU : r ∉ U := fun h => hold (hU r h).2.2.2
    have hr1 : 0 < r-1 := by have := hr.two_le; omega
    have hsize := (Nat.le_self_pow (show k+1 ≠ 0 by omega) Q).trans (Nat.le_of_dvd hr1 hord)
    refine ⟨insert r U,by rw [card_insert_of_notMem hrU,hcard],?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact ⟨hr,hr3,hsize.trans (Nat.sub_le _ _),hnew⟩
    · obtain ⟨hzP,hz3,hzL,hzD⟩ := hU z hz
      exact ⟨hzP,hz3,hzL,hzD.trans (seed_dvd_next (by decide : Odd Q) k)⟩

private theorem layer_dvd_binary {m k : ℕ} (hm : Odd m) (hmq : Q^k ∣ m) :
    seed (2^64) Q k ∣ 2^(64*m)+1 := by
  obtain ⟨u,hu⟩ := hmq
  have hMul : Odd (Q^k*u) := hu ▸ hm
  have huOdd : Odd u := Nat.Odd.of_mul_right hMul
  rw [hu,←mul_assoc]
  exact shift_odd_multiple huOdd (by rw [seed,←pow_mul])

private theorem binary_component_in_support {n m : ℕ} (hm : Odd m)
    (ha : n.factorization 2 = 64*m) : 2 ∈ n.primeFactors := by
  rw [←Nat.support_factorization,Finsupp.mem_support_iff,ha]
  have := hm.pos
  positivity

/-- A residue-two component beyond 5 is repeated and has even exponent. -/
theorem residue_two_repeated {n r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1) (h5 : n.factorization 5 = 1)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hr : r.Prime) (hr3 : r%3=2) (hr5 : 5<r) (hrN : r ∣ n) :
    r ∈ S ∧ Even (n.factorization r) := by
  have hr2 : r ≠ 2 := by omega
  have hmem := Nat.mem_primeFactors.mpr ⟨hr,hrN,hn.2.ne'⟩
  have he := other_residue_two_even hn h3 h5 hmem (by omega) hr3
  have hpos := hr.factorization_pos_of_dvd hn.2.ne' hrN
  refine ⟨(hS r).mpr ⟨hr,hr2,(hr.pow_dvd_iff_le_factorization hn.2.ne').mpr ?_⟩,he⟩
  obtain ⟨j,hj⟩ := he
  omega

/-- In particular, a large residue-two prime supplied by the seed is repeated. -/
theorem repeat_in_binary {n m r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : Odd m) (ha : n.factorization 2 = 64*m)
    (h3 : n.factorization 3 = 1) (h5 : n.factorization 5 = 1)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hr : r.Prime) (hr3 : r%3=2) (hr5 : 5<r) (hseed : r ∣ 2^(64*m)+1) :
    r ∈ S ∧ Even (n.factorization r) := by
  have hrN := factor_support hn (binary_component_in_support hm ha) hr (by omega)
    (show r ∣ successor n 2 by simpa only [successor,ha] using hseed)
  exact residue_two_repeated hn h3 h5 hS hr hr3 hr5 hrN

set_option maxRecDepth 4096 in
/-- At valuation 52 or more, the 54-place cap would leave only P and
very large residue-two primes. Their product is too small for the lower band. -/
theorem exponent_Q_valuation_le_51 {n m : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : Odd m) (ha : n.factorization 2 = 64*m)
    (h3 : n.factorization 3 = 1) (h5 : n.factorization 5 = 1)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hP : P ∈ S) (hcard : S.card ≤ 54)
    (hThin : (6001/6000:ℚ) < ∏ r ∈ S, (1+5/(r:ℚ))) : m.factorization Q ≤ 51 := by
  by_contra! h52
  obtain ⟨U,hUcard,hU⟩ := large_binary_witnesses 52
  have hDiv : Q^52 ∣ m := (primeQ.pow_dvd_iff_le_factorization hm.pos.ne').mpr (by omega)
  have hL := layer_dvd_binary hm hDiv
  have hsub : U ⊆ S := by
    intro r hr
    obtain ⟨hrP,hr3,hrQ,hrD⟩ := hU r hr
    exact (repeat_in_binary hn hm ha h3 h5 hS hrP hr3
      ((by decide : 5<Q).trans_le hrQ) (hrD.trans hL)).1
  have hPU : P ∉ U := by
    intro hp
    exact (by decide : P % 3 ≠ 2) (hU P hp).2.1
  have hEq : S = insert P U := (Finset.eq_of_subset_of_card_le (insert_subset hP hsub) (by
    rw [card_insert_of_notMem hPU,hUcard]
    exact hcard)).symm
  have hUpper : ∏ r ∈ U, (1+5/(r:ℚ)) ≤ (1+5/(Q:ℚ))^53 := calc
    _ ≤ ∏ _ ∈ U, (1+5/(Q:ℚ)) := by
      refine prod_le_prod ?_ ?_
      · intro r _
        exact add_nonneg (by norm_num) (div_nonneg (by norm_num) (Nat.cast_nonneg r))
      · intro r hr
        have hR : (Q:ℚ) ≤ r := by exact_mod_cast (hU r hr).2.2.1
        exact add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) (by norm_num [Q]) hR)
    _ = _ := by rw [prod_const,hUcard]
  rw [hEq,prod_insert hPU] at hThin
  have hMul := mul_le_mul_of_nonneg_left hUpper (by positivity : (0:ℚ) ≤ 1+5/(P:ℚ))
  have hNum : (1+5/(P:ℚ))*(1+5/(Q:ℚ))^53 < (6001/6000:ℚ) := by norm_num [P,Q]
  exact (hThin.trans_le hMul).not_ge hNum.le

#print axioms large_binary_witnesses
#print axioms repeat_in_binary
#print axioms exponent_Q_valuation_le_51

end Erdos1052FermatSix
