import Mathlib

/-! The full prime-power order of a fresh binary layer. -/

namespace Erdos1052LayerParity

theorem order_lifts_prime_power {G : Type*} [Monoid G] {f i : ℕ} {x : G}
    (hf : f.Prime) (hFin : orderOf x ≠ 0)
    (h : f ∣ orderOf (x ^ (f ^ i))) : f ^ (i+1) ∣ orderOf x := by
  by_contra hn
  let j := (orderOf x).factorization f
  let c := (orderOf x) / f ^ j
  have hj : j ≤ i := by
    have hh := mt (hf.pow_dvd_iff_le_factorization hFin).mpr hn
    change ¬ i+1 ≤ j at hh
    omega
  have hm : f ^ j * c = orderOf x :=
    Nat.mul_div_cancel' (Nat.ordProj_dvd (orderOf x) f)
  have hc : ¬ f ∣ c := Nat.not_dvd_ordCompl hf hFin
  have hd : orderOf x ∣ f ^ i * c := by
    rw [← hm]
    exact Nat.mul_dvd_mul (pow_dvd_pow f hj) (dvd_refl c)
  have hdiv : orderOf (x ^ (f ^ i)) ∣ c := by
    rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp hd
  exact hc (h.trans hdiv)

private theorem cast_binary_neg {q a : ℕ} (hq : q ∣ 2 ^ a + 1) :
    (2 : ZMod q) ^ a = -1 := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hq
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hz
  linear_combination hz

private theorem neg_not_one {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) : (-1 : ZMod q) ≠ 1 := by
  intro he
  have hz : (2 : ZMod q) = 0 := by linear_combination -he
  exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 q).mp hz))

theorem binary_order_32 {q a : ℕ} (hq : q.Prime) (h2 : q ≠ 2)
    (ha : a % 32 = 16) (hd : q ∣ 2 ^ a + 1) : 32 ∣ q - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  let u := 2*(a/32)+1
  have ea : a = u*16 := by dsimp [u]; omega
  let x : ZMod q := (2 : ZMod q)^u
  have hneg : x^16 = -1 := by
    dsimp [x]
    rw [← pow_mul, ← ea]
    exact cast_binary_neg hd
  have hone : x^32 = 1 := by
    rw [show (32 : ℕ) = 16 * 2 by decide, pow_mul, hneg]
    ring
  have hx : x ≠ 0 := by
    intro hm
    rw [hm, zero_pow (by decide : (32 : ℕ) ≠ 0)] at hone
    exact zero_ne_one hone
  have hdiv := orderOf_dvd_of_pow_eq_one hone
  have hnd : ¬ orderOf x ∣ 16 :=
    fun h => neg_not_one hq h2 (hneg.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  have tab : ∀ w : Fin 33, w.val ∣ 32 → ¬ w.val ∣ 16 → w.val = 32 := by decide +kernel
  have he := tab ⟨orderOf x, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hdiv)⟩ hdiv hnd
  exact he ▸ ZMod.orderOf_dvd_card_sub_one hx

/-- Quadratic reciprocity gives one more power of two than the order of the original base. -/
theorem binary_prime_mod64 {q a : ℕ} (hq : q.Prime) (h2 : q ≠ 2)
    (ha : a % 32 = 16) (hd : q ∣ 2 ^ a + 1) : 64 ∣ q - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨j, hj⟩ := binary_order_32 hq h2 ha hd
  have hq8 : q % 8 = 1 := by
    have := hq.two_le
    omega
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_two_iff h2).mpr (Or.inl hq8)
  let m := a / 16
  have ea : a = m * 16 := by dsimp [m]; omega
  have hneg : (r ^ m) ^ 32 = -1 := by
    calc
      _ = ((r ^ m) ^ 2) ^ 16 := pow_mul _ _ _
      _ = (2 : ZMod q) ^ a := by
        rw [pow_two, ← mul_pow, ← hr, ← pow_mul, ← ea]
      _ = _ := cast_binary_neg hd
  have hpow : (r ^ m) ^ 64 = 1 := by
    rw [show (64 : ℕ) = 32*2 by decide, pow_mul, hneg, neg_one_sq]
  have horder : orderOf (r ^ m) = 2^6 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime_pow (n:=5)
      (fun h => neg_not_one hq h2 (hneg.symm.trans h)) hpow
  have hnz : r ^ m ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : (64 : ℕ) ≠ 0)] at hpow
    exact zero_ne_one hpow
  have hh := ZMod.orderOf_dvd_card_sub_one hnz
  rw [horder] at hh
  exact hh

/-- A fresh layer at step `i` has the full factor `64*f^(i+1)` in its prime minus one. -/
theorem fresh_binary_layer_class {q u f i : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hf : f.Prime) (hfo : Odd f) (hfm : f % 32 = 1) (hu : u % 32 = 16)
    (hnew : q ∣ 2 ^ (u * f ^ (i+1)) + 1) (hold : ¬ q ∣ 2 ^ (u * f^i) + 1) :
    64 * f^(i+1) ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  let z : ZMod q := (2 : ZMod q)^u
  let x : ZMod q := z^(f^i)
  have hneg : x^f = -1 := by
    dsimp [x, z]
    rw [← pow_mul, ← pow_mul, ← pow_succ]
    exact cast_binary_neg hnew
  have hd : orderOf x ∣ 2*f := by
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm 2 f, pow_mul, hneg]
    ring
  have hfD : f ∣ orderOf x := by
    by_contra hnd
    have hc := (hf.coprime_iff_not_dvd.mpr hnd).symm
    have hx2 : x^2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (hc.dvd_of_dvd_mul_right hd)
    obtain ⟨v, hv⟩ := hfo
    have hx : x^f = x := by
      rw [hv, pow_succ, pow_mul, hx2, one_pow, one_mul]
    have hxneg : x + 1 = 0 := by rw [← hx, hneg, neg_add_cancel]
    have hh : ((2 ^ (u * f^i) + 1 : ℕ) : ZMod q) = 0 := by
      simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      rw [pow_mul]
      exact hxneg
    exact hold ((ZMod.natCast_eq_zero_iff _ _).mp hh)
  have hz0 : z ≠ 0 := by
    intro he
    dsimp only [x] at hneg
    rw [he, zero_pow (pow_ne_zero _ hf.ne_zero), zero_pow hf.ne_zero] at hneg
    exact one_ne_zero (neg_eq_zero.mp hneg.symm)
  have horder : orderOf z ∣ q-1 := ZMod.orderOf_dvd_card_sub_one hz0
  have hor0 : orderOf z ≠ 0 := by
    intro hz
    rw [hz, zero_dvd_iff] at horder
    have := hq.two_le
    omega
  have hfPow : f^(i+1) ∣ q-1 := (order_lifts_prime_power hf hor0 hfD).trans horder
  have hmp : f^(i+1) % 32 = 1 := by
    have h := (show f ≡ 1 [MOD 32] from hfm).pow (i+1)
    simpa [Nat.ModEq] using h
  have h64 : 64 ∣ q-1 := binary_prime_mod64 hq hq2
    (by rw [Nat.mul_mod, hu, hmp]) hnew
  have hcp : Nat.Coprime 64 (f^(i+1)) :=
    (((Nat.coprime_primes Nat.prime_two hf).mpr
      (fun he => Nat.not_even_iff_odd.mpr hfo (he ▸ (by decide : Even (2 : ℕ))))).pow_left 6).pow_right _
  exact hcp.mul_dvd_of_dvd_of_dvd h64 hfPow

#print axioms order_lifts_prime_power
#print axioms binary_order_32
#print axioms binary_prime_mod64
#print axioms fresh_binary_layer_class

end Erdos1052LayerParity
