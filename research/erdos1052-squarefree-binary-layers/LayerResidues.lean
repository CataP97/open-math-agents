import OrderLayers

/-! The residues of squarefree cyclotomic layers of the binary seed. -/

namespace Erdos1052BinaryLayers

open Polynomial Finset
open Erdos1052SquarefreeOrders (indices layer)
open private layer_dvd from OrderLayers

abbrev seed (m : ℕ) : ℕ := 16^m+1

private theorem divide_squarefree {d p : ℕ} (hp : p.Prime) (hs : Squarefree d) (hD : p ∣ d) :
    ∃ e : ℕ, d=p*e ∧ 0<e ∧ e<d ∧ ¬p ∣ e ∧ Squarefree e := by
  obtain ⟨e,he⟩ := hD
  have hd0 : d≠0 := hs.ne_zero
  have he0 : e≠0 := fun hz => hd0 (by simp [he,hz])
  have hdvd : e ∣ d := he ▸ dvd_mul_left e p
  have hlt : e<d := by
    rw [he]
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero he0)
  have hNo : ¬p∣e := by
    intro h
    exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp)
      (he ▸ Nat.mul_dvd_mul_left p h)
  exact ⟨e,he,Nat.pos_of_ne_zero he0,hlt,hNo,hs.squarefree_of_dvd hdvd⟩

/-- Passing to a new prime in the squarefree index inverts the previous
residue. The residue 17 is its own inverse modulo 32. -/
theorem squarefree_layer_eval : ∀ d : ℕ, Odd d → Squarefree d →
    (cyclotomic (2*d) (ZMod 32)).eval 16 = 17 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hOdd hS
    rcases eq_or_ne d 1 with rfl | hd₁
    · rw [mul_one,cyclotomic_two,eval_add,eval_X,eval_one]
      decide +kernel
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd₁
    obtain ⟨e,he,he0,heL,hNo,heS⟩ := divide_squarefree hp hS hpd
    have hO : Odd (p*e) := he ▸ hOdd
    have heOdd := Nat.Odd.of_mul_right hO
    have hpOdd := Nat.Odd.of_mul_left hO
    have hp2 : p ≠ 2 := fun hz => Nat.not_even_iff_odd.mpr hpOdd
      (hz.symm ▸ (by decide : Even (2:ℕ)))
    have hN : ¬p ∣ 2*e := fun h => ((hp.dvd_mul.mp h).resolve_left
      (fun h2 => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2))) |> hNo
    have heval := ih e heL heOdd heS
    have hProd := congrArg (Polynomial.eval (16:ZMod 32))
      (cyclotomic_expand_eq_cyclotomic_mul hp hN (ZMod 32))
    have hpZero : (16:ZMod 32)^p=0 := by
      rw [show p=2+(p-2) by have := hp.two_le; omega,pow_add,show (16:ZMod 32)^2=0 by decide,zero_mul]
    have hIndex : (2*e)*p=2*d := by rw [he]; ring
    rw [expand_eval,hpZero,←coeff_zero_eq_eval_zero,cyclotomic_coeff_zero _ (by omega : 1<2*e),
      eval_mul,heval,hIndex] at hProd
    calc
      _ = ((cyclotomic (2*d) (ZMod 32)).eval 16*17)*17 := by
        rw [mul_assoc,show (17:ZMod 32)*17=1 by decide,mul_one]
      _ = _ := by rw [←hProd,one_mul]

/-- The integral layer is positive, so its natural value has the same residue. -/
theorem squarefree_layer_mod32 {d : ℕ} (hd : Odd d) (hs : Squarefree d) :
    layer 16 (2*d)%32=17 := by
  have heval : 0 < (cyclotomic (2*d) ℤ).eval 16 := cyclotomic_pos' _ (by norm_num : (1:ℤ)<16)
  have habs : ((layer 16 (2*d):ℕ):ℤ) = (cyclotomic (2*d) ℤ).eval 16 := by
    unfold layer
    exact Int.natAbs_of_nonneg heval.le
  have cast : ((layer 16 (2*d):ℕ):ZMod 32) = 17 := calc
    _ = (((layer 16 (2*d):ℕ):ℤ):ZMod 32) := by push_cast; rfl
    _ = _ := by
      rw [habs,←squarefree_layer_eval d hd hs,←map_cyclotomic_int (2*d) (ZMod 32)]
      simpa only [Int.coe_castRingHom, Int.cast_ofNat] using
        (eval_intCast_map (Int.castRingHom (ZMod 32)) (cyclotomic (2*d) ℤ) 16).symm
  have h := (ZMod.natCast_eq_natCast_iff _ 17 32).mp (by simpa only [Nat.cast_ofNat] using cast)
  exact h

theorem layer_dvd_seed {d m : ℕ} (hm : Odd m) (hd : d ∣ m) : layer 16 (2*d) ∣ seed m := by
  apply layer_dvd (by decide : 1<16) hm.pos
  refine mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left _ hd,by have := hm.pos; omega⟩,?_⟩
  intro ho
  have hD := (Nat.mem_divisors.mp ho).1
  have he : 2∣m := (dvd_mul_right 2 d).trans hD
  exact Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr he)

private theorem neg_one_ne_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (-1:ZMod p)≠1 := by
  intro h
  have hZ : (2:ZMod p)=0 := by linear_combination -h
  have hD : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using hZ)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hD)

/-- Prime divisors of a binary seed with exponent 4 modulo 8 are 1 modulo 16. -/
theorem seed_prime_mod16 {m p : ℕ} (hm : Odd m) (hp : p.Prime) (hd : p ∣ seed m) : 16∣p-1 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    have he : Even (16^m) := (by decide : Even (16:ℕ)).pow_of_ne_zero hm.pos.ne'
    exact (Nat.not_even_iff_odd.mpr he.add_one) (even_iff_two_dvd.mpr hd)
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  simp only [seed,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] at hn
  let x : ZMod p := (2:ZMod p)^m
  have hxNeg : x^4 = -1 := by
    dsimp only [x]
    rw [←pow_mul,Nat.mul_comm m 4,pow_mul,show (2:ZMod p)^4=16 by norm_num]
    exact eq_neg_of_add_eq_zero_left hn
  have hx8 : x^8=1 := by rw [show (8:ℕ)=4*2 by decide,pow_mul,hxNeg,neg_one_sq]
  have ho : orderOf x=2^3 := orderOf_eq_prime_pow (n:=2)
    (fun h => neg_one_ne_one hp hp2 (hxNeg.symm.trans h)) hx8
  have hx0 : x≠0 := by intro h; rw [h,zero_pow (by decide : (8:ℕ)≠0)] at hx8; exact zero_ne_one hx8
  have hd8 := ZMod.orderOf_dvd_card_sub_one hx0
  rw [ho] at hd8
  have hp8 : p%8=1 := by
    obtain ⟨j,hj⟩ := hd8
    have := hp.two_le
    omega
  obtain ⟨r,hr⟩ := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl hp8)
  let y := r^m
  have hr2 : r^2=(2:ZMod p) := by simpa only [pow_two] using hr.symm
  have hyNeg : y^8 = -1 := by
    dsimp only [y]
    rw [show (8:ℕ)=2*4 by decide,pow_mul,pow_two,←mul_pow,←pow_two,hr2]
    exact hxNeg
  have hy16 : y^16=1 := by rw [show (16:ℕ)=8*2 by decide,pow_mul,hyNeg,neg_one_sq]
  have hyO : orderOf y=2^4 := orderOf_eq_prime_pow (n:=3)
    (fun h => neg_one_ne_one hp hp2 (hyNeg.symm.trans h)) hy16
  have hy0 : y≠0 := by intro h; rw [h,zero_pow (by decide : (16:ℕ)≠0)] at hy16; exact zero_ne_one hy16
  have hD := ZMod.orderOf_dvd_card_sub_one hy0
  rw [hyO] at hD
  exact hD

#print axioms squarefree_layer_eval
#print axioms squarefree_layer_mod32
#print axioms layer_dvd_seed
#print axioms seed_prime_mod16

end Erdos1052BinaryLayers
