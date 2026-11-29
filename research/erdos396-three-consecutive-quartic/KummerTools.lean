import Mathlib

/-! Finite carry counts and the unique prime-bearing row of a short window. -/

namespace Erdos396ConsecutiveQuartic

open Finset

def carryCuts (p depth n : ℕ) : Finset ℕ := (Icc 1 depth).filter fun j => p^j ≤ 2*(n%p^j)

theorem carry_cuts_supply {p depth n : ℕ} (hp : p.Prime) :
    (carryCuts p depth n).card ≤ n.centralBinom.factorization p := by
  let b := Nat.log p (n+n)+depth+2
  have hb : Nat.log p (n+n) < b := by dsimp [b]; omega
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul n,Nat.factorization_choose' hp hb]
  apply card_le_card
  intro j hj
  obtain ⟨hJ,hc⟩ := mem_filter.mp hj
  obtain ⟨hl,hu⟩ := mem_Icc.mp hJ
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,by dsimp [b]; omega⟩,?_⟩
  simpa only [←two_mul] using hc

theorem carry_cuts_transfer {p depth n m : ℕ} (h : n ≡ m [MOD p^depth]) :
    carryCuts p depth n = carryCuts p depth m := by
  ext j
  simp only [carryCuts,mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨hl,hj⟩,hc⟩
    have eq := h.of_dvd (Nat.pow_dvd_pow p hj)
    exact ⟨⟨hl,hj⟩,by rwa [←eq]⟩
  · rintro ⟨⟨hl,hj⟩,hc⟩
    have eq := h.of_dvd (Nat.pow_dvd_pow p hj)
    exact ⟨⟨hl,hj⟩,by rwa [eq]⟩

/-- At a small downward offset, one sufficiently large cofactor digit is a
carry at the second cut of the original binomial. -/
theorem second_digit_supplies {p m i : ℕ} (hp : p.Prime) (hi : i < p) (hd : p ≤ 2*(m%p)) :
    p ∣ (p*m+i).centralBinom := by
  have hr := Nat.mod_lt m hp.pos
  have hm := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hr)
  rw [Nat.mul_succ,←pow_two] at hm
  have hB : p*(m%p)+i < p^2 := (Nat.add_lt_add_left hi _).trans_le hm
  have hEq : p*m+i=p^2*(m/p)+(p*(m%p)+i) := by
    nth_rewrite 1 [←Nat.div_add_mod m p]
    ring
  have hMod : (p*m+i)%p^2 = p*(m%p)+i := by
    rw [hEq,Nat.mul_add_mod,Nat.mod_eq_of_lt hB]
  have hCarry : p^2 ≤ 2*((p*m+i)%p^2) := calc
    _ = p*p := pow_two p
    _ ≤ p*(2*(m%p)) := Nat.mul_le_mul_left _ hd
    _ = 2*(p*(m%p)) := by ring
    _ ≤ _ := by rw [hMod]; omega
  have hc : 2 ∈ carryCuts p 2 (p*m+i) := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,le_rfl⟩,hCarry⟩
  have hpos := (card_pos.mpr ⟨2,hc⟩).trans_le (carry_cuts_supply hp)
  exact Nat.dvd_of_factorization_pos hpos.ne'

/-- A prime no smaller than the window length can divide only one row. -/
theorem window_factorization_at_offset {p n w i : ℕ}
    (hw : w≤n) (hp : w≤p) (hi : i<w) (hd : p ∣ n-i) :
    (n.descFactorial w).factorization p = (n-i).factorization p := by
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply
    (fun j hj => (Nat.sub_pos_of_lt ((mem_range.mp hj).trans_le hw)).ne')]
  apply sum_eq_single i
  · intro j hj hjne
    have hjt := mem_range.mp hj
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have hiMod : i ≡ n [MOD p] := (Nat.modEq_iff_dvd' (by omega)).mpr hd
    have hjMod : j ≡ n [MOD p] := (Nat.modEq_iff_dvd' (by omega : j≤n)).mpr h
    have hEq := hjMod.trans hiMod.symm
    exact hjne (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt (hjt.trans_le hp),
      Nat.mod_eq_of_lt (hi.trans_le hp)] using hEq)
  · exact fun h => (h (mem_range.mpr hi)).elim

#print axioms carry_cuts_supply
#print axioms carry_cuts_transfer
#print axioms second_digit_supplies
#print axioms window_factorization_at_offset

end Erdos396ConsecutiveQuartic
