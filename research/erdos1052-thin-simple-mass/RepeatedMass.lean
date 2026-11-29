import ReciprocalBudget

/-! The budget for repeated primes bounds their actual unitary mass much more tightly. -/
namespace Erdos1052ThinSimpleMass

open Finset Erdos1052NonFermat Erdos1052WindowSupport
open private sum_le_product from ReciprocalBudget

theorem scaled_product_le_one {S : Finset ℕ} {f : ℕ→ℚ}
    (nonnegative : ∀ p∈S, 0≤f p) :
    (1-∑ p∈S, f p)*(∏ p∈S, (1+f p))≤1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S fresh ih =>
    have first : 0≤f p := nonnegative p (mem_insert_self p S)
    have rest : ∀ q∈S, 0≤f q := fun q hq => nonnegative q (mem_insert_of_mem hq)
    have sumPos := Finset.sum_nonneg rest
    have prodPos : 0≤∏ q∈S, (1+f q) :=
      Finset.prod_nonneg fun q hq => by linarith only [rest q hq]
    have localStep : (1-(f p+∑ q∈S, f q))*(1+f p)≤1-∑ q∈S, f q := by
      nlinarith only [mul_nonneg first sumPos, sq_nonneg (f p)]
    rw [sum_insert fresh, prod_insert fresh, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right localStep prodPos).trans (ih rest)

theorem repeated_mass_le {S : Finset ℕ} {e : ℕ→ℕ}
    (floor : ∀ p∈S, 25000≤p) (twice : ∀ p∈S, 2≤e p)
    (budget : (∏ p∈S, (1+5/(p:ℚ)))≤5001/5000) :
    (1-(1:ℚ)/625000000)*mass S e≤1 := by
  have positive (p : ℕ) (hp : p∈S) : (0:ℚ)<p := by
    exact_mod_cast (show 0<p from lt_of_lt_of_le (by decide) (floor p hp))
  have first := sum_le_product (T := S) (fun p => (5:ℚ)/p)
    (fun p hp => div_nonneg (by norm_num) (positive p hp).le)
  have per (p : ℕ) (hp : p∈S) : 1/(p:ℚ)^e p≤(5/(p:ℚ))/125000 := by
    have pos := positive p hp
    have big : (25000:ℚ)≤p := by exact_mod_cast floor p hp
    have powBound : (p:ℚ)^2≤(p:ℚ)^e p :=
      pow_le_pow_right₀ (by linarith only [big]) (twice p hp)
    have product : 25000*(p:ℚ)≤(p:ℚ)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr big) pos.le]
    calc
      _ ≤ 1/(p:ℚ)^2 := one_div_le_one_div_of_le (by positivity) powBound
      _ ≤ 1/(25000*(p:ℚ)) := one_div_le_one_div_of_le (by positivity) product
      _ = _ := by
        field_simp [pos.ne']
        norm_num
  have summed := Finset.sum_le_sum per
  rw [← Finset.sum_div] at summed
  have tail : (∑ p∈S, 1/(p:ℚ)^e p)≤1/625000000 := by
    linarith only [summed, first, budget]
  have scaled := scaled_product_le_one (S := S) (f := fun p => 1/(p:ℚ)^e p)
    (fun p hp => by have pos := positive p hp; positivity)
  have massNonnegative : 0 ≤ mass S e := by
    unfold mass
    exact Finset.prod_nonneg fun p hp => by have pos := positive p hp; positivity
  exact (mul_le_mul_of_nonneg_right (by linarith only [tail]) massNonnegative).trans scaled

end Erdos1052ThinSimpleMass

#print axioms Erdos1052ThinSimpleMass.scaled_product_le_one
#print axioms Erdos1052ThinSimpleMass.repeated_mass_le
