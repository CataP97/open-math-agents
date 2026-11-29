import SquarefreeExponent

/-! Distinct cyclotomic factors of a squarefree successor carry distinct orders. -/

namespace Erdos1052SquarefreeOrders

open Finset Polynomial

def indices (e : ℕ) : Finset ℕ := (2*e).divisors \ e.divisors

noncomputable def layer (b d : ℕ) : ℕ := ((cyclotomic d ℤ).eval (b : ℤ)).natAbs

private theorem index_properties {e d : ℕ} (he : 0 < e) (hd : d ∈ indices e) :
    d ∣ 2*e ∧ ¬d ∣ e := by
  obtain ⟨hleft,hright⟩ := mem_sdiff.mp hd
  exact ⟨(Nat.mem_divisors.mp hleft).1, fun h => hright (Nat.mem_divisors.mpr ⟨h,he.ne'⟩)⟩

theorem layer_product {b e : ℕ} (hb : 1 < b) (he : 0 < e) :
    ∏ d ∈ indices e, layer b d = b^e+1 := by
  have h := congrArg (Polynomial.eval (b : ℤ))
    (X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ
      (dvd_mul_left e 2) (by omega : 2*e ≠ 0))
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_prod] at h
  have hf : (b : ℤ)^(2*e)-1 = ((b : ℤ)^e-1)*((b : ℤ)^e+1) := by
    rw [show 2*e=e+e by omega,pow_add]
    ring
  rw [hf] at h
  have hn : 1 < b^e := hb.trans_le
    (by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < b) he)
  have hz : (1 : ℤ) < (b : ℤ)^e := by exact_mod_cast hn
  have hfactor : (b : ℤ)^e-1 ≠ 0 := by omega
  have z := congrArg Int.natAbs (mul_left_cancel₀ hfactor h)
  rw [←Int.natCast_pow,←Int.natCast_one,←Int.natCast_add] at z
  change Int.natAbsHom _ = b^e+1 at z
  simpa only [indices,layer,map_prod,Int.natAbsHom_apply] using z

private theorem layer_dvd {b e d : ℕ} (hb : 1 < b) (he : 0 < e) (hd : d ∈ indices e) :
    layer b d ∣ b^e+1 :=
  (layer_product hb he) ▸ (dvd_prod_of_mem (layer b) hd)

theorem layer_order {b e d p : ℕ} (hb : 1 < b) (he : 0 < e)
    (hs : Squarefree (b^e+1)) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : d ∈ indices e) (hpd : p ∣ layer b d) :
    orderOf (b : ZMod p) = d ∧ d ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hseed := hpd.trans (layer_dvd hb he hd)
  have hnot := odd_prime_not_dvd_exponent hp hp2 hs hseed
  have hpnd : ¬p ∣ d := by
    intro hdiv
    have h2e := hdiv.trans (index_properties he hd).1
    rcases hp.dvd_mul.mp h2e with h2 | he'
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
    · exact hnot he'
  have : NeZero (d : ZMod p) := NeZero.of_not_dvd (ZMod p) hpnd
  have hv : (p : ℤ) ∣ (cyclotomic d ℤ).eval (b : ℤ) :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpd)
  have hr : (cyclotomic d (ZMod p)).IsRoot (b : ZMod p) := by
    rw [IsRoot.def, ←map_cyclotomic_int d (ZMod p), ←Int.cast_natCast,
      eval_intCast_map,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hv
  have ho : orderOf (b : ZMod p) = d := (isRoot_cyclotomic_iff.mp hr).eq_orderOf.symm
  have hz : (b : ZMod p) ≠ 0 := by
    intro h
    have hpB := (ZMod.natCast_eq_zero_iff _ _).mp h
    have hdB := hpB.trans (dvd_pow_self b he.ne')
    have hseed' : p ∣ 1+b^e := by rwa [Nat.add_comm]
    exact hp.not_dvd_one ((Nat.dvd_add_left hdB).mp hseed')
  exact ⟨ho,ho ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz)⟩

theorem exact_layer {b e p : ℕ} (hb : 1 < b) (he : 0 < e)
    (hs : Squarefree (b^e+1)) (hp : p.Prime) (hp2 : p ≠ 2)
    (hseed : p ∣ b^e+1) :
    ∃! d, d ∈ indices e ∧ p ∣ layer b d ∧ orderOf (b : ZMod p) = d ∧ d ∣ p-1 := by
  rw [←layer_product hb he] at hseed
  obtain ⟨d,hd,hpD⟩ := (hp.prime.dvd_finsetProd_iff (layer b)).mp hseed
  obtain ⟨horder, hdiv⟩ := layer_order hb he hs hp hp2 hd hpD
  exact ⟨d,⟨hd,hpD,horder,hdiv⟩,fun d' h => h.2.2.1.symm.trans horder⟩

private theorem odd_prime_of_large_squarefree {m : ℕ} (hm : 2 < m) (hs : Squarefree m) :
    ∃ p, p.Prime ∧ p ≠ 2 ∧ p ∣ m := by
  by_cases h : 2 ∣ m
  · have he : m = 2*(m/2) := by rw [Nat.mul_comm 2,Nat.div_mul_cancel h]
    have hn : m/2 ≠ 1 := by omega
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hn
    have hp2 : p ≠ 2 := by
      intro hp2
      subst p
      have h4 : 2*2 ∣ m := by
        rw [he]
        exact mul_dvd_mul_left 2 hpd
      exact (Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two) h4
    exact ⟨p,hp,hp2,hpd.trans ⟨2,(Nat.div_mul_cancel h).symm⟩⟩
  · obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    exact ⟨p,hp,fun he => h (he ▸ hpd),hpd⟩

theorem distinct_layer_count {b e : ℕ} (hb : 3 ≤ b) (he : 0 < e) (hs : Squarefree (b^e+1)) :
    (indices e).card ≤ ((b^e+1).primeFactors.erase 2).card := by
  classical
  have hb' : 1 < b := by omega
  have exists_prime (d) (hd : d ∈ indices e) : ∃ p, p.Prime ∧ p ≠ 2 ∧ p ∣ layer b d := by
    obtain ⟨hin,hout⟩ := index_properties he hd
    have hdpos := Nat.pos_of_dvd_of_pos hin (by omega : 0 < 2*e)
    have hd1 : 1 < d := by
      by_contra! hle
      have h := Nat.le_antisymm hle hdpos
      exact hout (h.symm ▸ one_dvd e)
    have hl : 2 < layer b d := (show 2 ≤ b-1 by omega).trans_lt
      (sub_one_lt_natAbs_cyclotomic_eval (q:=b) hd1 (by omega))
    exact odd_prime_of_large_squarefree hl (hs.squarefree_of_dvd (layer_dvd hb' he hd))
  let p (d : ℕ) := if h : d ∈ indices e then (exists_prime d h).choose else 2
  have p_prop (d) (hd : d ∈ indices e) : (p d).Prime ∧ p d ≠ 2 ∧ p d ∣ layer b d := by
    unfold p
    rw [dif_pos hd]
    exact (exists_prime d hd).choose_spec
  apply card_le_card_of_injOn p
  · intro d hd
    obtain ⟨hp,hp2,hdp⟩ := p_prop d hd
    exact mem_erase.mpr ⟨hp2,Nat.mem_primeFactors.mpr
      ⟨hp,hdp.trans (layer_dvd hb' he hd),by positivity⟩⟩
  · intro d hd d' hd' hsame
    obtain ⟨hp,hp2,hpd⟩ := p_prop d hd
    obtain ⟨hp',hp2',hpd'⟩ := p_prop d' hd'
    have ha := (layer_order hb' he hs hp hp2 hd hpd).1
    have ha' := (layer_order hb' he hs hp' hp2' hd' hpd').1
    rw [←hsame] at ha'
    exact ha.symm.trans ha'

theorem odd_part_layer_count {b k m : ℕ} (hb : 3 ≤ b) (hm : Odd m)
    (hs : Squarefree (b^(2^k*m)+1)) :
    m.divisors.card ≤ ((b^(2^k*m)+1).primeFactors.erase 2).card := by
  have he : 0 < 2^k*m := Nat.mul_pos (Nat.two_pow_pos _) hm.pos
  apply le_trans ?_ (distinct_layer_count hb he hs)
  apply card_le_card_of_injOn (fun d : ℕ => 2^(k+1)*d)
  · intro d hd
    have hdv := (Nat.mem_divisors.mp hd).1
    obtain ⟨t,ht⟩ := hdv
    have hd' : (2^(k+1)*d) ∣ 2*(2^k*m) := ⟨t,by rw [ht,pow_succ]; ring⟩
    apply mem_sdiff.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨hd',by omega⟩,?_⟩
    intro h
    obtain ⟨u,hu⟩ := (Nat.mem_divisors.mp h).1
    have heq : 2^k*m = 2^k*(2*d*u) := by rw [hu,pow_succ]; ring
    have hm' := Nat.mul_left_cancel (Nat.two_pow_pos k) heq
    exact (Nat.not_even_iff_odd.mpr hm) ⟨d*u,by rw [hm']; ring⟩
  · intro d _ d' _ h
    exact Nat.mul_left_cancel (Nat.two_pow_pos (k+1)) h

#print axioms layer_product
#print axioms exact_layer
#print axioms distinct_layer_count
#print axioms odd_part_layer_count

end Erdos1052SquarefreeOrders
