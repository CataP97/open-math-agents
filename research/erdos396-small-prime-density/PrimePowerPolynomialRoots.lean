import Mathlib

/-! Bounding the residue classes that contain high prime-power roots. -/

namespace Erdos396PolynomialPrimeDensity

open Finset Polynomial

private theorem prime_power_dvd_int_iff_natAbs {p e : ℕ} {z : ℤ} :
    (p : ℤ)^e ∣ z ↔ p^e ∣ z.natAbs := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_natCast]

private theorem remove_factor_with_bounded_order {p k r : ℕ} (hp : p.Prime)
    {x y : ℤ} (hNo : ¬ (p : ℤ)^r ∣ x) (hProduct : (p : ℤ)^k ∣ x*y) :
    (p : ℤ)^(k-r) ∣ y := by
  by_cases hr : k ≤ r
  · simp [Nat.sub_eq_zero_of_le hr]
  have hAbs : x.natAbs ≠ 0 := by
    intro hx
    exact hNo (prime_power_dvd_int_iff_natAbs.mpr (hx ▸ dvd_zero _))
  obtain ⟨e,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hAbs p hp.ne_one
  have hE : e < r := by
    by_contra! h
    apply hNo
    apply prime_power_dvd_int_iff_natAbs.mpr
    rw [he]
    exact (Nat.pow_dvd_pow p h).trans (dvd_mul_right _ _)
  have hNat := prime_power_dvd_int_iff_natAbs.mp hProduct
  rw [Int.natAbs_mul,he] at hNat
  have hPow : p^k = p^e*p^(k-e) := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
  rw [hPow,mul_assoc] at hNat
  have hTail : p^(k-e) ∣ u*y.natAbs :=
    Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hNat
  have hReduced : p^(k-e) ∣ y.natAbs :=
    (hp.coprime_pow_of_not_dvd hu).symm.dvd_of_dvd_mul_left hTail
  exact prime_power_dvd_int_iff_natAbs.mpr
    ((Nat.pow_dvd_pow p (by omega)).trans hReduced)

/-- At a high enough precision, a polynomial of degree d can have roots
over at most d classes of a coarser prime-power modulus. Here the input
already contains at most one point from each coarse residue class. -/
theorem polynomial_near_root_count_of_injective {p : ℕ} (hp : p.Prime) (r j : ℕ)
    (f : Polynomial ℤ) (hLead : ¬ (p : ℤ)^j ∣ f.leadingCoeff) (X : Finset ℕ)
    (hInj : Set.InjOn (fun x : ℕ => x % p^r) (X : Set ℕ))
    (hRoots : ∀ x ∈ X, (p : ℤ)^(f.natDegree*r+j) ∣ f.eval (x : ℤ)) :
    X.card ≤ f.natDegree := by
  have main (d : ℕ) : ∀ F : Polynomial ℤ, F.natDegree = d →
      (¬ (p : ℤ)^j ∣ F.leadingCoeff) → ∀ T : Finset ℕ,
      Set.InjOn (fun x : ℕ => x % p^r) (T : Set ℕ) →
      (∀ x ∈ T, (p : ℤ)^(d*r+j) ∣ F.eval (x : ℤ)) → T.card ≤ d := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro F hD hL T hT hF
      by_cases hEmpty : T = ∅
      · simp [hEmpty]
      obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hEmpty
      by_cases hd : d = 0
      · have hf := eq_C_of_natDegree_eq_zero (hD.trans hd)
        have he : F.eval (a : ℤ) = F.leadingCoeff := by rw [hf,eval_C,leadingCoeff_C]
        have hRoot := hF a ha
        simp only [hd,zero_mul,zero_add,he] at hRoot
        exact (hL hRoot).elim
      let Q := F /ₘ (Polynomial.X - C (a : ℤ))
      have hQdeg : Q.natDegree = d-1 := by
        dsimp [Q]
        rw [natDegree_divByMonic _ (monic_X_sub_C _),hD,natDegree_X_sub_C]
      have hDne : F.degree ≠ 0 := fun h =>
        hd (hD.symm.trans (natDegree_eq_of_degree_eq_some h))
      have hQlead : Q.leadingCoeff = F.leadingCoeff := leadingCoeff_divByMonic_X_sub_C F hDne _
      have hEval (b : ℕ) : ((b : ℤ)-(a : ℤ)) * Q.eval (b : ℤ) =
          F.eval (b : ℤ) - F.eval (a : ℤ) := by
        have he := congrArg (fun G : Polynomial ℤ => G.eval (b : ℤ))
          (F.modByMonic_add_div (Polynomial.X - C (a : ℤ)))
        rw [modByMonic_X_sub_C_eq_C_eval,eval_add,eval_mul,eval_C,eval_sub,eval_X,eval_C] at he
        change F.eval (a : ℤ) + ((b : ℤ)-(a : ℤ))*Q.eval (b : ℤ) = F.eval (b : ℤ) at he
        linear_combination he
      have hExp : Q.natDegree*r+j = d*r+j-r := by
        rw [hQdeg]
        have hMul : d*r=(d-1)*r+r := by
          conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ d by omega)]
          rw [Nat.add_mul,one_mul]
        rw [hMul]
        omega
      have hNew (b : ℕ) (hb : b ∈ T.erase a) :
          (p : ℤ)^(Q.natDegree*r+j) ∣ Q.eval (b : ℤ) := by
        obtain ⟨hba,hbT⟩ := mem_erase.mp hb
        have hNo : ¬ (p : ℤ)^r ∣ (b : ℤ)-(a : ℤ) := by
          intro h
          have hMod : a ≡ b [MOD p^r] := (Nat.modEq_iff_dvd).mpr (by simpa using h)
          exact hba ((hT ha hbT hMod).symm)
        have hProd : (p : ℤ)^(d*r+j) ∣ ((b : ℤ)-(a : ℤ))*Q.eval (b : ℤ) := by
          rw [hEval]
          exact dvd_sub (hF b hbT) (hF a ha)
        rw [hExp]
        exact remove_factor_with_bounded_order hp hNo hProd
      have hSmall : Q.natDegree < d := by omega
      have hRest := ih Q.natDegree hSmall Q rfl (hQlead.symm ▸ hL) (T.erase a)
        (hT.mono (by exact_mod_cast erase_subset a T)) hNew
      rw [card_erase_of_mem ha,hQdeg] at hRest
      omega
  exact main f.natDegree f rfl hLead X hInj hRoots

/-- The same bound for the image of a root set in the coarser modulus. -/
theorem polynomial_near_root_class_count {p : ℕ} (hp : p.Prime) (r j : ℕ)
    (f : Polynomial ℤ) (hLead : ¬ (p : ℤ)^j ∣ f.leadingCoeff) (X : Finset ℕ)
    (hRoots : ∀ x ∈ X, (p : ℤ)^(f.natDegree*r+j) ∣ f.eval (x : ℤ)) :
    (X.image fun x => x % p^r).card ≤ f.natDegree := by
  classical
  let R := X.image fun x => x % p^r
  have hx (q : {x : ℕ // x ∈ R}) : ∃ x ∈ X, x%p^r = q.val := mem_image.mp q.prop
  choose section' hSecX hSecEq using hx
  let T := R.attach.image section'
  have hSecInj : Function.Injective section' := by
    intro x y h
    apply Subtype.ext
    rw [←hSecEq x,←hSecEq y,h]
  have hTCard : T.card = R.card := by
    rw [show T = R.attach.image section' from rfl,card_image_of_injective _ hSecInj,card_attach]
  have hTInj : Set.InjOn (fun x : ℕ => x % p^r) (T : Set ℕ) := by
    intro x hx y hy he
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    change section' a % p^r = section' b % p^r at he
    rw [hSecEq a,hSecEq b] at he
    exact congrArg section' (Subtype.ext he)
  have hTRoot (x : ℕ) (hx : x ∈ T) : (p : ℤ)^(f.natDegree*r+j) ∣ f.eval (x : ℤ) := by
    obtain ⟨q,_,rfl⟩ := mem_image.mp hx
    exact hRoots _ (hSecX q)
  change R.card ≤ _
  rw [←hTCard]
  exact polynomial_near_root_count_of_injective hp r j f hLead T hTInj hTRoot

#print axioms polynomial_near_root_class_count

end Erdos396PolynomialPrimeDensity
