import KummerTools

/-! A quartic with three consecutive factored rows and a uniform large-prime cutoff. -/

namespace Erdos396ConsecutiveQuartic

open Finset

def endpoint (u : ℕ) : ℕ := (u^2-4)*(u^2-3)/6

private theorem square_mod_six {u : ℕ} (hu : u%6=3) : u^2%6=3 := by
  rw [Nat.pow_mod,hu]

/-- Consecutive rows, with the denominator cleared. -/
theorem rows {u : ℕ} (hu : u%6=3) : 5 ≤ endpoint u ∧
    6*endpoint u=(u^2-3)*(u^2-4) ∧
    6*(endpoint u-1)=(u^2-6)*(u^2-1) ∧
    6*(endpoint u-2)=(u^2-7)*u^2 := by
  let a := u^2
  have ha9 : 9 ≤ a := Nat.pow_le_pow_left (by omega : 3≤u) 2
  have ha : a%6=3 := square_mod_six hu
  have hd : (a-3)%6=0 := by omega
  have h6 : 6 ∣ a-3 := Nat.dvd_iff_mod_eq_zero.mpr hd
  have hN : 6*endpoint u=(a-3)*(a-4) := by
    change 6*((a-4)*(a-3)/6)=(a-3)*(a-4)
    rw [Nat.mul_div_cancel' (h6.mul_left _),Nat.mul_comm]
  have hlo5 : 5≤a-4 := by omega
  have hlo6 : 6≤a-3 := by omega
  have hN5 : 5≤endpoint u := by
    have hm := Nat.mul_le_mul hlo6 hlo5
    omega
  let z := a-7
  have h1 : (a-3)*(a-4) = (a-6)*(a-1)+6 := by
    rw [show a-3=z+4 by omega,show a-4=z+3 by omega,
      show a-6=z+1 by omega,show a-1=z+6 by omega]
    ring
  have h2 : (a-3)*(a-4) = (a-7)*a+12 := by
    rw [show a-3=z+4 by omega,show a-4=z+3 by omega]
    have hza : a=z+7 := by omega
    change (z+4)*(z+3) = z*a+12
    rw [hza]
    ring
  refine ⟨hN5,hN,?_,?_⟩
  · change 6*(endpoint u-1)=(a-6)*(a-1)
    omega
  · change 6*(endpoint u-2)=(a-7)*a
    omega

private theorem split_factor_no_dvd {u k p : ℕ} (hk : k < u) (hp : p.Prime)
    (hcut : 2*u < p) : ¬ p ∣ u^2-k^2 := by
  rw [Nat.pow_two_sub_pow_two]
  intro hd
  rcases hp.dvd_mul.mp hd with h | h
  · have := Nat.le_of_dvd (by omega : 0<u+k) h
    omega
  · have := Nat.le_of_dvd (by omega : 0<u-k) h
    omega

private theorem quotient_data {p r x y : ℕ} (hp : p.Prime)
    (hx : 0<x) (hxBig : x < p^2) (hY : ¬ p ∣ y)
    (hrow : 6*r=x*y) (hd : p ∣ r) :
    ∃ l m : ℕ, 0<l ∧ x=p*l ∧ r=p*m ∧ 6*m=l*y ∧ ¬ p^2 ∣ r := by
  have hpx := (hp.dvd_mul.mp (hrow ▸ hd.mul_left 6)).resolve_right hY
  have hNo : ¬ p^2 ∣ r := by
    intro h
    have hD : p^2 ∣ x*y := hrow ▸ h.mul_left 6
    have hC := (hp.coprime_iff_not_dvd.mpr hY).pow_left 2
    exact hxBig.not_ge (Nat.le_of_dvd hx (hC.dvd_of_dvd_mul_right hD))
  obtain ⟨l,hl⟩ := hpx
  obtain ⟨m,hm⟩ := hd
  have hlp : 0<l := by by_contra! bad; simp [show l=0 by omega,hl] at hx
  have hEq : 6*m=l*y := Nat.mul_left_cancel hp.pos (calc
    _ = 6*r := by rw [hm]; ring
    _ = x*y := hrow
    _ = _ := by rw [hl]; ring)
  exact ⟨l,m,hlp,hl,hm,hEq,hNo⟩

private theorem quotient_bound {p u l d : ℕ} (hp : p.Prime) (hcut : 2*u<p)
    (hx : u^2-d=p*l) : 4*l<p := by
  have h4 : 4*u^2 < p^2 := calc
    _ = (2*u)^2 := by ring
    _ < _ := Nat.pow_lt_pow_left hcut (by decide)
  apply (Nat.mul_lt_mul_left hp.pos).mp
  calc
    p*(4*l)=4*(p*l) := by ring
    _ = 4*(u^2-d) := by rw [hx]
    _ ≤ 4*u^2 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ < p*p := by rw [←pow_two]; exact h4

private theorem prime_square_mod_six {p : ℕ} (hp : p.Prime) (h6 : 6<p) : p^2%6=1 := by
  have h2 : ¬ (2:ℕ) ∣ p := fun h => by
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have h3 : ¬ (3:ℕ) ∣ p := fun h => by
    have he := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h
    omega
  rw [Nat.dvd_iff_mod_eq_zero] at h2 h3
  have hR : p%6=1 ∨ p%6=5 := by omega
  rw [Nat.pow_mod]
  rcases hR with h | h <;> rw [h]

private theorem quotient_square_mod {p x l v : ℕ} (hp : p.Prime) (h6 : 6<p)
    (hX : x=p*l) (hV : x%6=v) : l^2%6=v^2%6 := by
  have h := congrArg (fun z : ℕ => z^2%6) hX
  change x^2%6=(p*l)^2%6 at h
  rw [mul_pow,Nat.mul_mod,prime_square_mod_six hp h6,one_mul,Nat.mod_mod] at h
  exact h.symm.trans (by rw [Nat.pow_mod,hV])

private theorem carry_from_six_residue {p m y : ℕ} (hM : 6*m ≡ y [MOD 6*p])
    (hylo : 3*p ≤ y) (hyhi : y < 6*p) : p ≤ 2*(m%p) := by
  have hy6 := (hM.dvd_iff (dvd_mul_right 6 p)).mp (dvd_mul_right 6 m)
  obtain ⟨r,rfl⟩ := hy6
  have hrlt : r < p := by omega
  have he := hM.mul_left_cancel' (by decide : (6:ℕ)≠0)
  change m%p=r%p at he
  rw [he,Nat.mod_eq_of_lt hrlt]
  omega

private theorem positive_residue {p l r a : ℕ} (h : l^2%6=r) :
    p*l^2+a ≡ p*r+a [MOD 6*p] := by
  have hm : l^2 ≡ r [MOD 6] := by
    change l^2%6=r%6
    rw [←h,Nat.mod_mod]
  have hn := (hm.mul_left' p).add_right a
  rwa [Nat.mul_comm p 6] at hn

private theorem large_supply_for_row {u i p : ℕ} (hu : u%6=3) (hi : i<3)
    (hp : p.Prime) (hcut : 2*u<p) (hDiv : p ∣ endpoint u-i) :
    p ∣ (endpoint u).centralBinom ∧ ¬ p^2 ∣ endpoint u-i := by
  obtain ⟨hn5,hr0,hr1,hr2⟩ := rows hu
  let a := u^2
  have ha9 : 9≤a := Nat.pow_le_pow_left (by omega : 3≤u) 2
  have ha : a%6=3 := square_mod_six hu
  have hp6 : 6<p := by omega
  have hcut2 : a < p^2 := by
    exact Nat.pow_lt_pow_left (by omega : u<p) (by decide : (2:ℕ)≠0)
  have finish {m : ℕ} (hM : endpoint u-i=p*m) (hcar : p≤2*(m%p)) :
      p ∣ (endpoint u).centralBinom := by
    have hb : endpoint u = p*m+i := by omega
    rw [hb]
    exact second_digit_supplies hp (by omega) hcar
  interval_cases i
  · obtain ⟨l,m,hlpos,hl,hM,hEq,hNo⟩ := quotient_data hp
      (show 0<a-3 by omega) ((Nat.sub_le a 3).trans_lt hcut2)
      (show ¬p ∣ a-4 by exact split_factor_no_dvd (by omega : 2<u) hp hcut)
      (by simpa only [Nat.sub_zero,a] using hr0) hDiv
    have hsmall := quotient_bound hp hcut hl
    have h0 := quotient_square_mod hp hp6 hl (show (a-3)%6=0 by omega)
    norm_num at h0
    have hId : 6*m+l=p*l^2 := calc
      _ = l*((a-4)+1) := by rw [hEq]; ring
      _ = _ := by rw [show a-4+1=a-3 by omega,hl]; ring
    have hmod : 6*m+l ≡ (6*p-l)+l [MOD 6*p] := by
      rw [hId,Nat.sub_add_cancel (by omega : l≤6*p)]
      simpa only [Nat.ModEq,mul_zero,add_zero,Nat.mod_self,Nat.zero_mod] using
        (positive_residue (p:=p) (a:=0) h0)
    exact ⟨finish hM (carry_from_six_residue (Nat.ModEq.add_right_cancel' l hmod) (by omega) (by omega)),hNo⟩
  · have hP1 : ¬ p ∣ a-1 := by
      simpa only [a,one_pow] using (split_factor_no_dvd (by omega : 1<u) hp hcut)
    obtain ⟨l,m,_,hl,hM,hEq,hNo⟩ := quotient_data hp
      (show 0<a-6 by omega) ((Nat.sub_le a 6).trans_lt hcut2) hP1 hr1 hDiv
    have hsmall := quotient_bound hp hcut hl
    have h3 := quotient_square_mod hp hp6 hl (show (a-6)%6=3 by omega)
    norm_num at h3
    have hId : 6*m = p*l^2+5*l := by
      rw [hEq,show a-1=a-6+5 by omega,hl]
      ring
    have hmod : 6*m ≡ 3*p+5*l [MOD 6*p] := by
      rw [hId,Nat.mul_comm 3 p]
      exact positive_residue h3
    exact ⟨finish hM (carry_from_six_residue hmod (by omega) (by omega)),hNo⟩
  · have hnP : ¬ p ∣ a := fun h => by
      have := Nat.le_of_dvd (by omega : 0<u) (hp.dvd_of_dvd_pow h)
      omega
    obtain ⟨l,m,_,hl,hM,hEq,hNo⟩ := quotient_data hp
      (show 0<a-7 by omega) ((Nat.sub_le a 7).trans_lt hcut2) hnP hr2 hDiv
    have hsmall := quotient_bound hp hcut hl
    have h4 := quotient_square_mod hp hp6 hl (show (a-7)%6=2 by omega)
    norm_num at h4
    have hId : 6*m = p*l^2+7*l := calc
      _ = l*a := hEq
      _ = l*((a-7)+7) := by rw [Nat.sub_add_cancel (by omega : 7≤a)]
      _ = _ := by rw [hl]; ring
    have hmod : 6*m ≡ 4*p+7*l [MOD 6*p] := by
      rw [hId,Nat.mul_comm 4 p]
      exact positive_residue h4
    exact ⟨finish hM (carry_from_six_residue hmod (by omega) (by omega)),hNo⟩

/-- Every prime above twice the parameter pays its entire valuation in the
three-term downward window. -/
theorem large_primes_pay {u p : ℕ} (hu : u%6=3) (hp : p.Prime) (hcut : 2*u<p) :
    ((endpoint u).descFactorial 3).factorization p ≤ (endpoint u).centralBinom.factorization p := by
  by_cases hdiv : p ∣ (endpoint u).descFactorial 3
  swap
  · rw [Nat.factorization_eq_zero_of_not_dvd hdiv]
    exact Nat.zero_le _
  rw [Nat.descFactorial_eq_prod_range] at hdiv
  obtain ⟨i,hi,hI⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdiv
  have hn5 := (rows hu).1
  have hi3 := mem_range.mp hi
  obtain ⟨hSupply,hNo⟩ := large_supply_for_row hu hi3 hp hcut hI
  rw [window_factorization_at_offset (by omega) (by omega) hi3 hI]
  have hVal : (endpoint u-i).factorization p ≤ 1 := by
    by_contra! h
    exact hNo ((hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega))
  exact hVal.trans (hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero _) hSupply)

#print axioms rows
#print axioms large_primes_pay

end Erdos396ConsecutiveQuartic
