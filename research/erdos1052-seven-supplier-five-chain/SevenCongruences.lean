import Mathlib

/-! Exact local congruences for a component contributing one copy of seven. -/

namespace Erdos1052SevenSources

theorem binary_no_seven (a : ℕ) : ¬ 7 ∣ 1+2^a := by
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (1+2^a) 7).mpr hd
  have hz' : (2 : ZMod 7)^a+1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, add_comm 1] using hz
  have hv := eq_neg_of_add_eq_zero_left hz'
  have hthree : (2 : ZMod 7)^3 = 1 := by decide
  have hc : ((2 : ZMod 7)^a)^3 = 1 := by
    rw [←pow_mul, Nat.mul_comm a, pow_mul, hthree, one_pow]
  rw [hv] at hc
  exact (by decide : (-1 : ZMod 7)^3 ≠ 1) hc

theorem binary_no_five {a : ℕ} (ha : 4 ∣ a) : ¬ 5 ∣ 1+2^a := by
  obtain ⟨k,rfl⟩ := ha
  have h : (2^(4*k) : ℕ) ≡ 1 [MOD 5] := by
    simpa only [pow_mul,one_pow] using (show (2^4 : ℕ) ≡ 1 [MOD 5] by decide).pow k
  have hmod : (1+2^(4*k))%5 = (2:ℕ)%5 := h.add_left 1
  intro hd
  exact (by decide : (2:ℕ)%5 ≠ 0) (hmod.symm.trans (Nat.mod_eq_zero_of_dvd hd))

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1800000 in
private theorem exact_seven_rows :
    ∀ q : Fin 49, ∀ e : Fin 42,
      ((1+q.val^e.val)%7=0 ∧ (1+q.val^e.val)%49≠0) ↔
      e.val%2=1 ∧ e.val%7≠0 ∧
      (if e.val%3=0 then
        (q.val%7=3 ∨ q.val%7=5 ∨ q.val%7=6) ∧ q.val≠19 ∧ q.val≠31 ∧ q.val≠48
      else q.val%7=6 ∧ q.val≠48) := by
  decide +kernel

theorem exact_seven {q e : ℕ} (hq : q%7≠0) :
    (7 ∣ 1+q^e ∧ ¬ 49 ∣ 1+q^e) ↔
      e%2=1 ∧ e%7≠0 ∧
        (if e%3=0 then
          (q%7=3 ∨ q%7=5 ∨ q%7=6) ∧ q%49≠19 ∧ q%49≠31 ∧ q%49≠48
        else q%7=6 ∧ q%49≠48) := by
  have hqmod : (q%49)%7 = q%7 := Nat.mod_mod_of_dvd _ (by decide)
  have hunits : ∀ r : Fin 49, r.val%7≠0 → r.val^42%49=1 := by decide +kernel
  have hperiod : q^42 ≡ 1 [MOD 49] := by
    change q^42%49=1
    rw [Nat.pow_mod]
    exact hunits ⟨q%49,Nat.mod_lt _ (by decide)⟩ (by simpa only [hqmod] using hq)
  have hred : q^e ≡ (q%49)^(e%42) [MOD 49] := calc
    q^e = q^(e%42)*(q^42)^(e/42) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
    _ ≡ (q%49)^(e%42)*1^(e/42) [MOD 49] :=
      ((Nat.mod_modEq q 49).symm.pow _).mul (hperiod.pow _)
    _ = _ := by simp
  have h49 : (1+q^e)%49 = (1+(q%49)^(e%42))%49 := hred.add_left 1
  have h7 : (1+q^e)%7 = (1+(q%49)^(e%42))%7 :=
    Nat.ModEq.of_dvd (by decide : 7∣49) (hred.add_left 1)
  simp only [Nat.dvd_iff_mod_eq_zero, h7, h49]
  simpa only [hqmod, Nat.mod_mod_of_dvd e (by decide : 2∣42),
    Nat.mod_mod_of_dvd e (by decide : 3∣42), Nat.mod_mod_of_dvd e (by decide : 7∣42)] using
      exact_seven_rows ⟨q%49,Nat.mod_lt _ (by decide)⟩ ⟨e%42,Nat.mod_lt _ (by decide)⟩

theorem shared_simple_bounds {q : ℕ} (hq : q%6=1) (h7 : 7 ∣ 1+q) :
    (q%42=13 ∧ 13≤q) ∧
    (5 ∣ 1+q → q%210=139 ∧ 139≤q) ∧
    (25 ∣ 1+q → q%1050=349 ∧ 349≤q) := by
  have h7' := Nat.mod_eq_zero_of_dvd h7
  refine ⟨by omega, ?_, ?_⟩
  · intro h
    have h35 : (5*7 : ℕ) ∣ 1+q := (by decide : Nat.Coprime 5 7).mul_dvd_of_dvd_of_dvd h h7
    have h35' := Nat.mod_eq_zero_of_dvd h35
    norm_num at h35'
    omega
  · intro h
    have h175 : (25*7 : ℕ) ∣ 1+q := (by decide : Nat.Coprime 25 7).mul_dvd_of_dvd_of_dvd h h7
    have h175' := Nat.mod_eq_zero_of_dvd h175
    norm_num at h175'
    omega

#print axioms binary_no_seven
#print axioms binary_no_five
#print axioms exact_seven
#print axioms shared_simple_bounds

end Erdos1052SevenSources
