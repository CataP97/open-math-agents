import Mathlib

/-! Count quotient residues for which every position in a carry block succeeds. -/

namespace Erdos396CarryBlocks

open Finset

def fullCarryResidues (p e : ℕ) : Finset ℕ :=
  (range (p ^ e)).filter (fun x =>
    (Icc 1 e).filter (fun r => p^r ≤ 2*(x % p^r)) = Icc 1 e)

theorem mem_fullCarryResidues {p e x : ℕ} :
    x ∈ fullCarryResidues p e ↔ x < p ^ e ∧ ∀ r ∈ Icc 1 e, p ^ r ≤ 2 * (x % p ^ r) := by
  rw [fullCarryResidues, mem_filter, mem_range, filter_eq_self]

private theorem digit_threshold {h a v d : ℕ} (hv : v < a) (hcarry : a ≤ 2 * v) :
    (2*h+1)*a ≤ 2*(v+a*d) ↔ h ≤ d := by
  constructor
  · intro hc
    by_contra! hd
    have hb := Nat.mul_le_mul_left (2*a) (show d+1 ≤ h by omega)
    nlinarith only [hc, hb, hv]
  · intro hd
    have hb := Nat.mul_le_mul_left (2*a) hd
    nlinarith only [hb, hcarry]

theorem quotient_remainder {a v d : ℕ} (ha : 0 < a) (hv : v < a) :
    (v + a*d) % a = v ∧ (v + a*d) / a = d := by
  simp [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ ha, Nat.mod_eq_of_lt hv,
    Nat.div_eq_of_lt hv]

private theorem carry_extension (h e : ℕ) (he : 0 < e) :
    fullCarryResidues (2*h+1) (e+1) =
      ((fullCarryResidues (2*h+1) e).product (Ico h (2*h+1))).image
        (fun w => w.1 + (2*h+1)^e * w.2) := by
  let p := 2*h+1
  change fullCarryResidues p (e+1) =
    ((fullCarryResidues p e).product (Ico h p)).image (fun w => w.1 + p^e * w.2)
  have ha : 0 < p^e := Nat.pow_pos (by simp [p])
  ext x
  constructor
  · intro hx
    obtain ⟨hx, carries⟩ := mem_fullCarryResidues.mp hx
    let v := x % p^e
    let d := x / p^e
    have hv : v < p^e := Nat.mod_lt _ ha
    have hxd : x = v + p^e*d := (Nat.mod_add_div x (p^e)).symm
    have hd : d < p := (Nat.div_lt_iff_lt_mul ha).mpr (by simpa [pow_succ, Nat.mul_comm] using hx)
    have hV : v ∈ fullCarryResidues p e := by
      refine mem_fullCarryResidues.mpr ⟨hv, ?_⟩
      intro r hr
      have hr' := mem_Icc.mp hr
      have hpow : p^r ∣ p^e := pow_dvd_pow p hr'.2
      have hmod : v % p^r = x % p^r := Nat.mod_mod_of_dvd _ hpow
      rw [hmod]
      exact carries r (mem_Icc.mpr ⟨hr'.1, by omega⟩)
    have hcarry : p^e ≤ 2*v := by
      exact carries e (mem_Icc.mpr ⟨by omega, by omega⟩)
    have htop := carries (e+1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rw [Nat.mod_eq_of_lt hx, pow_succ, Nat.mul_comm (p^e) p, hxd] at htop
    have hh : h ≤ d := (digit_threshold hv hcarry).mp htop
    exact mem_image.mpr ⟨(v,d), mem_product.mpr ⟨hV, mem_Ico.mpr ⟨hh,hd⟩⟩, hxd.symm⟩
  · intro hx
    obtain ⟨⟨v,d⟩,hvd,rfl⟩ := mem_image.mp hx
    obtain ⟨hV,hD⟩ := mem_product.mp hvd
    obtain ⟨hv,hcarry⟩ := mem_fullCarryResidues.mp hV
    obtain ⟨hh,hd⟩ := mem_Ico.mp hD
    have hx : v+p^e*d < p^(e+1) := by
      rw [pow_succ]
      have hh := Nat.mul_le_mul_left (p^e) (Nat.succ_le_of_lt hd)
      nlinarith only [hv,hh]
    refine mem_fullCarryResidues.mpr ⟨hx, ?_⟩
    intro r hr
    obtain ⟨hr1, hr2⟩ := mem_Icc.mp hr
    by_cases hrs : r ≤ e
    · have huv := (quotient_remainder (d:=d) ha hv).1
      have hpow : p^r ∣ p^e := pow_dvd_pow p hrs
      have hmod : (v+p^e*d)%p^r = v%p^r := by
        rw [← Nat.mod_mod_of_dvd _ hpow, huv]
      rw [hmod]
      exact hcarry r (mem_Icc.mpr ⟨hr1,hrs⟩)
    · have hr' : r = e+1 := by omega
      subst r
      have hlower := hcarry e (mem_Icc.mpr ⟨by omega,le_rfl⟩)
      rw [Nat.mod_eq_of_lt hv] at hlower
      rw [Nat.mod_eq_of_lt hx, pow_succ, Nat.mul_comm (p^e) p]
      exact (digit_threshold hv hlower).mpr hh

private theorem one_digit_count (h : ℕ) : (fullCarryResidues (2*h+1) 1).card = h := by
  have eq : fullCarryResidues (2*h+1) 1 = Ico (h+1) (2*h+1) := by
    ext x
    rw [mem_fullCarryResidues, mem_Ico]
    simp only [Icc_self, mem_singleton, forall_eq, pow_one]
    constructor
    · rintro ⟨hx,hc⟩
      rw [Nat.mod_eq_of_lt hx] at hc
      omega
    · rintro ⟨hx,hlt⟩
      rw [Nat.mod_eq_of_lt hlt]
      omega
  rw [eq, Nat.card_Ico]
  omega

/-- The first digit has h choices and each later digit has h+1 choices. -/
theorem full_carry_count (h e : ℕ) :
    (fullCarryResidues (2*h+1) (e+1)).card = h*(h+1)^e := by
  induction e with
  | zero => simpa using one_digit_count h
  | succ e ih =>
    let p := 2*h+1
    let a := p^(e+1)
    have ha : 0 < a := Nat.pow_pos (by simp [p])
    let rows := (fullCarryResidues p (e+1)).product (Ico h p)
    have hj : Set.InjOn (fun w : ℕ×ℕ => w.1 + a*w.2) ↑rows := by
      intro x hx y hy hxy
      have hxv := (mem_fullCarryResidues.mp (mem_product.mp hx).1).1
      have hyv := (mem_fullCarryResidues.mp (mem_product.mp hy).1).1
      have aX := quotient_remainder (d:=x.2) ha hxv
      have aY := quotient_remainder (d:=y.2) ha hyv
      exact Prod.ext (aX.1.symm.trans ((congrArg (· % a) hxy).trans aY.1))
        (aX.2.symm.trans ((congrArg (· / a) hxy).trans aY.2))
    have hcard : rows.card = (fullCarryResidues p (e+1)).card * (Ico h p).card :=
      card_product _ _
    rw [carry_extension h (e+1) (by omega), card_image_of_injOn hj, hcard]
    dsimp only [p]
    rw [ih,
      Nat.card_Ico, show 2*h+1-h = h+1 by omega, pow_succ, Nat.mul_assoc]

#print axioms quotient_remainder
#print axioms full_carry_count

end Erdos396CarryBlocks
