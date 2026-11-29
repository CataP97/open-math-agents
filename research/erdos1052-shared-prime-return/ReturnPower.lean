import Mathlib

namespace Erdos1052SharedPrimeReturn

private theorem two_pow_dvd {i j : ℕ} (h : i ≤ j) : (2:ℕ)^i ∣ 2^j :=
  ⟨2^(j-i), by rw [←pow_add,Nat.add_comm i,Nat.sub_add_cancel h]⟩

private theorem odd_square_mod_four {z : ℕ} (h : Odd z) : z^2 % 4 = 1 := by
  have hd : 4 ∣ z^2-1 := (by decide : 4 ∣ 8).trans (Nat.eight_dvd_sq_sub_one_of_odd h)
  have h1 : 1 ≤ z^2 := Nat.one_le_of_lt (pow_pos h.pos _)
  have hm := ((Nat.modEq_iff_dvd' h1).mpr hd).symm
  exact hm

/-- Composing the unary edges gives the affine return, and every digit in
its remainder lies strictly below the total binary place value. -/
theorem affine_return {x edge : ℕ → ℕ} {length : ℕ}
    (hL : 0 < length) (positive : ∀ i < length, 0 < edge i)
    (steps : ∀ i < length, x i + 1 = 2^edge i * x (i+1)) :
    ∃ u S : ℕ, length ≤ u ∧ 0 < S ∧ S < 2^u ∧ x 0 + S = 2^u * x length := by
  have go (j : ℕ) (hj : j ≤ length) :
      ∃ u S : ℕ, j ≤ u ∧ (0 < j → 0 < S) ∧ S < 2^u ∧ x 0 + S = 2^u * x j := by
    induction j with
    | zero => exact ⟨0,0,le_rfl,by omega,by decide,by simp⟩
    | succ j ih =>
      obtain ⟨u,S,hju,_,hS,hexact⟩ := ih (by omega)
      have hjL : j < length := by omega
      have hpos := positive j hjL
      have hpow : 2 ≤ 2^edge j := by
        simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0 < 2) hpos)
      refine ⟨u+edge j,S+2^u,by omega,fun _ => by positivity,?_,?_⟩
      · rw [pow_add]
        have hmul := Nat.mul_le_mul_left (2^u) hpow
        omega
      · calc
          _ = 2^u * (x j + 1) := by rw [←add_assoc,hexact,Nat.mul_add,mul_one]
          _ = _ := by rw [steps j hjL,pow_add,mul_assoc]
  obtain ⟨u,S,hju,hpos,hS,hexact⟩ := go length le_rfl
  exact ⟨u,S,hju,hpos hL,hS,hexact⟩

/-- If a base-two seed prime is one less than a power of two, it is 3. -/
theorem seed_of_binary_predecessor {p a u : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (seed : p ∣ 2^a+1) (heq : p+1 = 2^u) : p = 3 := by
  have hpge := hp.two_le
  have hu : 2 ≤ u := by
    by_contra! h
    interval_cases u <;> norm_num at heq <;> omega
  have hpM : (2^u-1).Prime := by rwa [←heq, Nat.add_sub_cancel]
  have huP := (Nat.prime_of_pow_sub_one_prime (by omega : u ≠ 1) hpM).2
  by_contra! hp3
  have hu2 : u ≠ 2 := by
    rintro rfl
    norm_num at heq
    omega
  have huOdd := huP.odd_of_ne_two hu2
  let : Fact p.Prime := ⟨hp⟩
  have hcast := congrArg (fun n : ℕ => (n : ZMod p)) heq
  push_cast at hcast
  have hpzero : (p : ZMod p) = 0 := ZMod.natCast_self p
  have hplus : (2 : ZMod p)^u = 1 := by simpa only [hpzero,zero_add] using hcast.symm
  have hz := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr seed
  push_cast at hz
  have hminus : (2 : ZMod p)^a = -1 := eq_neg_of_add_eq_zero_left hz
  have hswap : ((2 : ZMod p)^a)^u = ((2 : ZMod p)^u)^a := by
    rw [←pow_mul,←pow_mul,Nat.mul_comm a u]
  rw [hminus,huOdd.neg_one_pow,hplus,one_pow] at hswap
  have hTwo : (2 : ZMod p) = 0 := by linear_combination -hswap
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast hTwo)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)

/-- Positive affine return to a p-power supplies at most half the exponent. -/
theorem return_budget {p d f D S : ℕ} (hp : 2 ≤ p) (hf : 0 < f) (hfd : f ≤ d)
    (hS : 0 < S) (hSD : S < D) (hexact : p^d+S = D*p^f) :
    2*f ≤ d ∧ (2*f = d → D = p^f+1) := by
  let g := d-f
  let P := p^f
  let G := p^g
  have hPD : 1 < P := Nat.one_lt_pow hf.ne' (by omega)
  have hpow : p^d = G*P := by dsimp only [G,P,g]; rw [←pow_add,Nat.sub_add_cancel hfd]
  rw [hpow] at hexact
  change G*P+S = D*P at hexact
  have hDG : G < D := by
    by_contra! h
    have hh := Nat.mul_le_mul_right P h
    omega
  let H := D-G
  have hD : D = G+H := by dsimp only [H]; omega
  have hH : 1 ≤ H := by dsimp only [H]; omega
  have hident : S = P*H := by
    rw [hD,Nat.add_mul,Nat.mul_comm H P] at hexact
    omega
  have habove := Nat.mul_le_mul_left (P-1) hH
  rw [mul_one] at habove
  have hcancel : (P-1)*H+H = P*H := calc
    _ = (P-1)*H+1*H := by rw [one_mul]
    _ = (P-1+1)*H := (Nat.add_mul _ _ _).symm
    _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ P)]
  have hPG : P ≤ G := by omega
  have hfg : f ≤ g := by
    by_contra! hcontra
    exact (Nat.not_lt_of_ge hPG) (Nat.pow_lt_pow_right (by omega) hcontra)
  refine ⟨by dsimp only [g] at hfg; omega,?_⟩
  intro he
  have hgf : g = f := by dsimp only [g]; omega
  have hGP : G = P := by simp only [G,P,hgf]
  have hH1 : H = 1 := by
    by_contra! h
    have hlarge := Nat.mul_le_mul_left (P-1) (show 2 ≤ H by omega)
    omega
  rw [hD,hGP,hH1]

/-- For an odd seed prime, equality in the return budget gives the unique
length-two data 3^2, 5, 3 and unit binary gains. -/
theorem seed_return {p a d f length : ℕ} {x edge : ℕ → ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (seed : p ∣ 2^a+1)
    (hf : 0 < f) (hfd : f ≤ d) (hL : 2 ≤ length)
    (first : x 0 = p^d) (last : x length = p^f)
    (positive : ∀ i < length, 0 < edge i)
    (steps : ∀ i < length, x i + 1 = 2^edge i * x (i+1)) :
    2*f ≤ d ∧ (2*f = d → p = 3 ∧ d = 2 ∧ f = 1 ∧ length = 2 ∧
      x 1 = 5 ∧ edge 0 = 1 ∧ edge 1 = 1) := by
  obtain ⟨u,S,hLu,hS,hSD,hexact⟩ := affine_return (by omega : 0 < length) positive steps
  rw [first,last] at hexact
  obtain ⟨hbound,heq⟩ := return_budget hp.two_le hf hfd hS hSD hexact
  refine ⟨hbound,?_⟩
  intro hd
  have hu : 2 ≤ u := hL.trans hLu
  have hPow := (heq hd).symm
  have hEven4 : 4 ∣ (2:ℕ)^u := by
    simpa only [show (2:ℕ)^2 = 4 by decide] using (two_pow_dvd hu)
  have hOddp := hp.odd_of_ne_two hp2
  have hoddF : Odd f := by
    rcases Nat.even_or_odd f with ⟨j,hj⟩ | hodd
    · have hsq : p^f=(p^j)^2 := by rw [hj,pow_add,pow_two]
      have hh : (p^j)^2 % 4 = 1 := odd_square_mod_four hOddp.pow
      rw [←hPow,hsq,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,hh] at hEven4
      norm_num at hEven4
    · exact hodd
  have hdiv : p+1 ∣ 2^u := by
    rw [←hPow]
    simpa only [one_pow] using hoddF.nat_add_dvd_pow_add_pow p 1
  obtain ⟨v,_,hv⟩ := Nat.dvd_prime_pow Nat.prime_two |>.mp hdiv
  have hp3 := seed_of_binary_predecessor hp hp2 seed hv
  subst p
  obtain ⟨m,hm⟩ := hoddF
  have h3 : (3:ℕ)^f ≡ 3 [MOD 8] := by
    have hs : (3:ℕ)^2 ≡ 1 [MOD 8] := by decide
    rw [show f = 2*m+1 by omega,pow_succ,pow_mul]
    simpa only [one_pow,one_mul] using (hs.pow m).mul_right 3
  have hfour : 2^u ≡ 4 [MOD 8] := by
    rw [←hPow]
    exact h3.add_right 1
  have hu2 : u = 2 := by
    by_contra! hnot
    have hthree : 3 ≤ u := by omega
    have he8 : 8 ∣ (2:ℕ)^u := by simpa only [show (2:ℕ)^3 = 8 by decide] using two_pow_dvd hthree
    rw [Nat.dvd_iff_mod_eq_zero] at he8
    rw [Nat.ModEq,he8] at hfour
    contradiction
  rw [hu2] at hPow
  norm_num at hPow
  have hf1 : f = 1 := (Nat.pow_right_injective (by decide : 2 ≤ 3)) (by
    norm_num
    omega)
  have hd2 : d = 2 := by omega
  have hL2 : length = 2 := by omega
  have h0 := positive 0 (by omega)
  have h1 := positive 1 (by omega)
  have hstep0 := steps 0 (by omega)
  have hstep1 := steps 1 (by omega)
  rw [hd2] at first
  rw [hf1,hL2] at last
  simp only [Nat.zero_add, first, last] at hstep0 hstep1
  norm_num at hstep0 hstep1
  have he0 : edge 0 = 1 := by
    by_contra! h
    have hfour : 4 ∣ (2:ℕ)^edge 0 := by
      simpa only [show (2:ℕ)^2 = 4 by decide] using two_pow_dvd (show 2 ≤ edge 0 by omega)
    have hh : 4 ∣ 10 := hstep0 ▸ hfour.mul_right (x 1)
    norm_num at hh
  rw [he0] at hstep0
  norm_num at hstep0
  have hx1 : x 1 = 5 := by omega
  rw [hx1] at hstep1
  have he1 : edge 1 = 1 := by
    apply Nat.pow_right_injective (by decide : 2 ≤ 2)
    norm_num at hstep1 ⊢
    omega
  exact ⟨rfl,hd2,hf1,hL2,hx1,he0,he1⟩

#print axioms affine_return
#print axioms seed_of_binary_predecessor
#print axioms return_budget
#print axioms seed_return

end Erdos1052SharedPrimeReturn
