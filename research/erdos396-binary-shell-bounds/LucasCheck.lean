import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-! A fast kernel-checkable Lucas certificate with ordinary modular powers. -/
namespace Erdos396Eighteen

def powerMod (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%p
  | f+1, e =>
    let w := powerMod p a f (e/2)
    (w*w*(if e%2=0 then 1 else a))%p

lemma powerMod_correct (p a : ℕ) : ∀ {f e : ℕ}, e < 2^f →
    powerMod p a f e = a^e%p := by
  intro f
  induction f with
  | zero =>
    intro e h
    have z : e=0 := by simpa using h
    subst e
    simp [powerMod]
  | succ f ih =>
    intro e h
    have half : e/2 < 2^f := by rw [pow_succ] at h; omega
    have step := (Nat.mod_modEq (a^(e/2)) p)
    have eq := ih half
    simp only [powerMod,eq]
    have add := Nat.div_add_mod e 2
    by_cases even : e%2=0
    · have qe : (e/2)+(e/2)=e := by omega
      simp only [if_pos even,mul_one]
      change (a^(e/2)%p*(a^(e/2)%p)) ≡ a^e [MOD p]
      exact (step.mul step).trans (by rw [←pow_add,qe])
    · have qe : (e/2)+(e/2)+1=e := by omega
      simp only [if_neg even]
      change (a^(e/2)%p*(a^(e/2)%p))*a ≡ a^e [MOD p]
      exact ((step.mul step).mul (Nat.ModEq.refl a)).trans (by rw [←pow_add,←pow_succ,qe])

private lemma pow_eq_one_iff {p a f e : ℕ} (p2 : 2≤p) (bound : e<2^f) :
   (a:ZMod p)^e = 1 ↔ powerMod p a f e = 1 := by
  rw [powerMod_correct p a bound]
  have one : 1%p=1 := Nat.mod_eq_of_lt (by omega)
  simpa only [Nat.cast_pow,Nat.cast_one,Nat.ModEq,one] using
    (ZMod.natCast_eq_natCast_iff (a^e) 1 p)

/-- Verify a factored p−1 Lucas certificate without evaluating large powers. -/
theorem check_prime (p a f : ℕ) (L : List (ℕ × ℕ)) (p2 : 2≤p)
    (bound : p-1<2^f) (prod : (L.map fun q => q.1^q.2).prod = p-1)
    (prime : ∀ q∈L,q.1.Prime)
    (one : powerMod p a f (p-1) = 1)
    (miss : ∀ q∈L,powerMod p a f ((p-1)/q.1) ≠ 1) : p.Prime := by
  refine lucas_primality p (a:ZMod p) ((pow_eq_one_iff p2 bound).mpr one) ?_
  intro q qp qd eq
  rw [←prod] at qd
  obtain ⟨d,dm,dq⟩ := (Prime.dvd_prod_iff qp.prime).mp qd
  obtain ⟨entry,em,rfl⟩ := List.mem_map.mp dm
  have eqp := (Nat.prime_dvd_prime_iff_eq qp (prime entry em)).mp (qp.dvd_of_dvd_pow dq)
  have smaller : (p-1)/entry.1 < 2^f := (Nat.div_le_self _ _).trans_lt bound
  exact miss entry em ((pow_eq_one_iff p2 smaller).mp (eqp ▸ eq))

end Erdos396Eighteen
#print axioms Erdos396Eighteen.powerMod_correct
#print axioms Erdos396Eighteen.check_prime
