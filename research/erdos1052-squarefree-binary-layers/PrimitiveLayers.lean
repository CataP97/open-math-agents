import LayerResidues

/-! Large squarefree layers, and primes that must send a factor outside the seed. -/

namespace Erdos1052BinaryLayers

open Polynomial
open Erdos1052SquarefreeOrders (layer)
open private divide_squarefree from LayerResidues

private theorem layer_root {d p : ℕ} (hpd : p ∣ layer 16 (2*d)) :
    (cyclotomic (2*d) (ZMod p)).IsRoot 16 := by
  have hv : (p:ℤ) ∣ (cyclotomic (2*d) ℤ).eval 16 :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpd)
  rw [IsRoot.def,←map_cyclotomic_int (2*d) (ZMod p)]
  have he := eval_intCast_map (Int.castRingHom (ZMod p)) (cyclotomic (2*d) ℤ) 16
  calc
    _ = (↑((cyclotomic (2*d) ℤ).eval (16:ℤ)) : ZMod p) := by
      simpa only [Int.coe_castRingHom, Int.cast_ofNat] using he
    _ = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hv

private theorem odd_prime_not_dvd_two {p : ℕ} (hp : p.Prime) (hp2 : p≠2) : ¬p∣2 :=
  fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)

private theorem sixteen_nonzero {p : ℕ} (hp : p.Prime) (hp2 : p≠2) : (16:ZMod p)≠0 := by
  intro h
  have hD := (ZMod.natCast_eq_zero_iff 16 p).mp (by simpa only [Nat.cast_ofNat] using h)
  have hD' : p∣(2:ℕ)^4 := hD
  exact odd_prime_not_dvd_two hp hp2 (hp.dvd_of_dvd_pow hD')

/-- An imprimitive prime in a squarefree index comes from a smaller order. -/
theorem imprimitive_order {d p : ℕ} (hp : p.Prime) (hp2 : p≠2) (hS : Squarefree d)
    (hD : p∣d) (hl : p∣layer 16 (2*d)) : ∃ e : ℕ, d=p*e ∧ 0<e ∧ 2*e∣p-1 := by
  obtain ⟨e,he,he0,_,hE,_⟩ := divide_squarefree hp hS hD
  let : Fact p.Prime := ⟨hp⟩
  have hnot : ¬p∣2*e := fun h => hE ((hp.dvd_mul.mp h).resolve_left (odd_prime_not_dvd_two hp hp2))
  let : NeZero ((2*e:ℕ):ZMod p) := NeZero.of_not_dvd (ZMod p) hnot
  have hr := layer_root hl
  have hIdx : 2*d=p^1*(2*e) := by rw [he,pow_one]; ring
  rw [hIdx] at hr
  have hPri := (isRoot_cyclotomic_prime_pow_mul_iff_of_charP (p:=p)).mp hr
  have hO := ZMod.orderOf_dvd_card_sub_one (sixteen_nonzero hp hp2)
  rw [←hPri.eq_orderOf] at hO
  exact ⟨e,he,he0,hO⟩

/-- A layer whose largest index prime is above the threshold has only
primitive factors, provided large common prime divisors are excluded. -/
theorem large_layer_order {B d m ell p : ℕ} (hm : Odd m) (hd : d∣m) (hS : Squarefree d)
    (hell : ell.Prime) (hellD : ell∣d) (hellB : B<ell)
    (hmax : ∀ q : ℕ, q.Prime → q∣d → q ≤ ell)
    (hNo : ∀ q : ℕ, q.Prime → B<q → q∣m → ¬q∣seed m)
    (hp : p.Prime) (hpd : p∣layer 16 (2*d)) :
    orderOf (16:ZMod p)=2*d ∧ B<p ∧ 16*d∣p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hseed := hpd.trans (layer_dvd_seed hm hd)
  have h16 := seed_prime_mod16 hm hp hseed
  have hp2 : p≠2 := fun he => by rw [he] at h16; exact (by decide : ¬(16:ℕ)∣2-1) h16
  have hn : ¬p∣d := by
    intro hP
    obtain ⟨e,hde,he,ho⟩ := imprimitive_order hp hp2 hS hP hpd
    have hmaxp := hmax p hp hP
    rw [hde] at hellD
    rcases hell.dvd_mul.mp hellD with hl | hl
    · have heq := (Nat.prime_dvd_prime_iff_eq hell hp).mp hl
      exact hNo p hp (by omega) (hP.trans hd) hseed
    · have hlE := Nat.le_of_dvd he hl
      have hmO := Nat.le_of_dvd (by have := hp.two_le; omega : 0<p-1) ho
      omega
  have hnd : ¬p∣2*d := fun h => hn ((hp.dvd_mul.mp h).resolve_left (odd_prime_not_dvd_two hp hp2))
  let : NeZero ((2*d:ℕ):ZMod p) := NeZero.of_not_dvd (ZMod p) hnd
  have hOrd := (isRoot_cyclotomic_iff.mp (layer_root hpd)).eq_orderOf.symm
  have hD := ZMod.orderOf_dvd_card_sub_one (sixteen_nonzero hp hp2)
  rw [hOrd] at hD
  have hB : B<p := by
    have hdl := Nat.le_of_dvd (Nat.pos_of_ne_zero hS.ne_zero) hellD
    have hdp := Nat.le_of_dvd (by have := hp.two_le; omega : 0<p-1) hD
    omega
  have hdO : Odd d := by
    obtain ⟨k,hk⟩ := hd
    exact Nat.Odd.of_mul_left (show Odd (d*k) from hk ▸ hm)
  have hcop : (16:ℕ).Coprime d := hdO.coprime_two_left.pow_left 4
  exact ⟨hOrd,hB,hcop.mul_dvd_of_dvd_of_dvd h16 ((dvd_mul_left d 2).trans hD)⟩

private theorem modulus_of_all_factors (k : ℕ) : ∀ n : ℕ, 0<n →
    (∀ p, p.Prime → p∣n → p≡1 [MOD k]) → n≡1 [MOD k] := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hAll
    rcases eq_or_ne n 1 with rfl | hn1
    · exact Nat.ModEq.refl _
    obtain ⟨p,hp,hpD⟩ := Nat.exists_prime_and_dvd hn1
    obtain ⟨j,hj⟩ := hpD
    have hj0 : 0<j := by by_contra! bad; simp [hj,show j=0 by omega] at hn
    have hjN : j<n := by
      rw [hj]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hj0
    have hJ := ih j hjN hj0 (fun r hr hd => hAll r hr (hd.trans (hj ▸ dvd_mul_left _ _)))
    have hP := hAll p hp (hj ▸ dvd_mul_right p j)
    rw [hj]
    simpa only [one_mul] using hP.mul hJ

/-- A squarefree layer has a prime 17 modulo 32; for a sufficiently
large index the prime has the full primitive order. -/
theorem prime_from_large_layer {B d m ell : ℕ} (hm : Odd m) (hd : d∣m) (hS : Squarefree d)
    (hell : ell.Prime) (hellD : ell∣d) (hellB : B<ell)
    (hmax : ∀ q : ℕ, q.Prime → q∣d → q ≤ ell)
    (hNo : ∀ q : ℕ, q.Prime → B<q → q∣m → ¬q∣seed m) :
    ∃ p : ℕ, p.Prime ∧ p∣seed m ∧ B<p ∧ p%32=17 ∧ orderOf (16:ZMod p)=2*d ∧ 16*d∣p-1 := by
  have hdO : Odd d := by
    obtain ⟨j,hj⟩ := hd
    exact Nat.Odd.of_mul_left (show Odd (d*j) from hj ▸ hm)
  have hZ := squarefree_layer_mod32 hdO hS
  have hD := layer_dvd_seed hm hd
  obtain ⟨p,hp,hpd,h17⟩ : ∃ p : ℕ, p.Prime ∧ p∣layer 16 (2*d) ∧ p%32=17 := by
    by_contra! bad
    have hF (p : ℕ) (hp : p.Prime) (hpd : p∣layer 16 (2*d)) : p≡1 [MOD 32] := by
      obtain ⟨j,hj⟩ := seed_prime_mod16 hm hp (hpd.trans hD)
      have hp2 := hp.two_le
      have hNot := bad p hp hpd
      change p%32=1
      omega
    have he := modulus_of_all_factors 32 _ (by omega) hF
    change layer 16 (2*d)%32=1 at he
    omega
  obtain ⟨ho,hB,hFull⟩ := large_layer_order hm hd hS hell hellD hellB hmax hNo hp hpd
  exact ⟨p,hp,hpd.trans hD,hB,h17,ho,hFull⟩

/-- Every selected source sends an odd factor whose residue excludes binary origin. -/
theorem successor_has_outside_factor {m p : ℕ} (hm : Odd m) (hp : p%32=17) :
    ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r∣(p+1)/2 ∧ r%16≠1 ∧ ¬r∣seed m := by
  let z := (p+1)/2
  have hZ : z%16=9 := by dsimp only [z]; omega
  have hZodd : Odd z := Nat.odd_iff.mpr (by omega)
  have hZpos : 0<z := hZodd.pos
  obtain ⟨r,hr,hrZ,hr16⟩ : ∃ r : ℕ, r.Prime ∧ r∣z ∧ r%16≠1 := by
    by_contra! hAll
    have h := modulus_of_all_factors 16 z hZpos (fun r hp hd => by
      change r%16=1
      exact hAll r hp hd)
    change z%16=1 at h
    omega
  have hr2 : r≠2 := fun he => Nat.not_even_iff_odd.mpr hZodd (even_iff_two_dvd.mpr (he ▸ hrZ))
  refine ⟨r,hr,hr2,hrZ,hr16,fun hSeed => hr16 ?_⟩
  obtain ⟨j,hj⟩ := seed_prime_mod16 hm hr hSeed
  have := hr.two_le
  omega

#print axioms imprimitive_order
#print axioms large_layer_order
#print axioms prime_from_large_layer
#print axioms successor_has_outside_factor

end Erdos1052BinaryLayers
