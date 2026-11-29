import CarryBlockCount

/-! Exact local thresholds for the carry condition on a single aligned row. -/

namespace Erdos396CarryBlocks

open Finset

def carryPositions (p depth m : ℕ) : Finset ℕ :=
  (Icc 1 depth).filter (fun r => p^r ≤ 2*(m % p^r))

theorem mem_carryPositions {p d m r : ℕ} :
    r ∈ carryPositions p d m ↔ 1 ≤ r ∧ r ≤ d ∧ p^r ≤ 2*(m % p^r) := by
  simp only [carryPositions, mem_filter, mem_Icc, and_assoc]

private theorem initial_zero {p e c r : ℕ} (hp : 2 ≤ p) (hr : r ≤ e) :
    ¬ p^r ≤ 2*((p^e*c) % p^r) := by
  have hd : p^r ∣ p^e*c := dvd_mul_of_dvd_left (pow_dvd_pow p hr) c
  rw [Nat.mod_eq_zero_of_dvd hd, mul_zero]
  exact Nat.not_le_of_lt (Nat.pow_pos (by omega : 0 < p))

private theorem shifted_carry {p e c r : ℕ} (hp : 2 ≤ p) :
    (p^(e+r) ≤ 2*((p^e*c) % p^(e+r))) ↔ p^r ≤ 2*(c % p^r) := by
  rw [pow_add, Nat.mul_mod_mul_left,
    show 2 * (p^e * (c % p^r)) = p^e * (2*(c % p^r)) by ring]
  have hp0 : 0 < p^e := Nat.pow_pos (by omega)
  exact ⟨fun h => le_of_mul_le_mul_left h hp0, Nat.mul_le_mul_left _⟩

theorem prefix_card_bound {p e c d : ℕ} (hp : 2 ≤ p) :
    (carryPositions p d (p^e*c)).card ≤ d-e := by
  have hsub : carryPositions p d (p^e*c) ⊆ Icc (e+1) d := by
    intro r hr
    obtain ⟨_,hle,hc⟩ := mem_carryPositions.mp hr
    have hr' : e < r := lt_of_not_ge (fun h => initial_zero hp h hc)
    exact mem_Icc.mpr ⟨by omega, hle⟩
  calc
    _ ≤ (Icc (e+1) d).card := card_le_card hsub
    _ = _ := by rw [Nat.card_Icc]; omega

/-- The first possible prefix success is equivalent to the quotient's low block
consisting entirely of carry positions. -/
theorem shortest_prefix_iff {p e c : ℕ} (hp : 2 ≤ p) :
    e ≤ (carryPositions p (2*e) (p^e*c)).card ↔ c % p^e ∈ fullCarryResidues p e := by
  have eq : carryPositions p (2*e) (p^e*c) =
      (carryPositions p e c).image (fun r => e+r) := by
    ext r
    constructor
    · intro hr
      obtain ⟨_,hr2,hc⟩ := mem_carryPositions.mp hr
      have hr' : e < r := lt_of_not_ge (fun h => initial_zero hp h hc)
      let i := r-e
      have hx : e+i=r := by omega
      have hc' : p^i ≤ 2*(c % p^i) := (shifted_carry (e:=e) hp).mp (by simpa only [hx] using hc)
      exact mem_image.mpr ⟨i,mem_carryPositions.mpr ⟨by omega,by omega,hc'⟩,hx⟩
    · intro hr
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
      obtain ⟨hi1,hi2,hc⟩ := mem_carryPositions.mp hi
      exact mem_carryPositions.mpr ⟨by omega,by omega,(shifted_carry hp).mpr hc⟩
  rw [eq, card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]
  have heq : (Icc 1 e).card = e := by rw [Nat.card_Icc]; omega
  have hm (r) (hr : r ∈ Icc 1 e) : (c % p^e) % p^r = c % p^r :=
    Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (mem_Icc.mp hr).2)
  constructor
  · intro h
    have hfull : carryPositions p e c = Icc 1 e := eq_of_subset_of_card_le
      (filter_subset _ _) (by simpa only [heq] using h)
    refine mem_fullCarryResidues.mpr ⟨Nat.mod_lt _ (Nat.pow_pos (by omega)), ?_⟩
    intro r hr
    rw [hm r hr]
    have hr' : r ∈ carryPositions p e c := hfull.symm ▸ hr
    exact (mem_carryPositions.mp hr').2.2
  · intro h
    have hfull : carryPositions p e c = Icc 1 e := filter_eq_self.mpr (by
      intro r hr
      simpa only [hm r hr] using (mem_fullCarryResidues.mp h).2 r hr)
    rw [hfull,heq]

def midpoint (p e : ℕ) : ℕ := (p^e+1)/2

theorem midpoint_eq {p e : ℕ} (ho : Odd p) :
    2*midpoint p e = p^e+1 := by
  have h := Nat.odd_iff.mp (ho.pow (n:=e))
  unfold midpoint
  omega

theorem midpoint_carries {p e : ℕ} (hp : 2 ≤ p) (ho : Odd p) (he : 0 < e) :
    midpoint p e ∈ fullCarryResidues p e := by
  have he' : p ≤ p^e := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < p) he
  have ht := midpoint_eq (e:=e) ho
  refine mem_fullCarryResidues.mpr ⟨by omega, ?_⟩
  intro r hr
  obtain ⟨hr1, hr2⟩ := mem_Icc.mp hr
  let a := p^r
  have ha : 1 < a := by
    have hb : p ≤ p^r := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < p) hr1
    omega
  let v := midpoint p e % a
  have hv : v < a := Nat.mod_lt _ (by omega)
  have hm := (Nat.mod_modEq (midpoint p e) a).mul_left 2
  change (2*v)%a = (2*midpoint p e)%a at hm
  have hrD : a ∣ p^e := pow_dvd_pow _ hr2
  rw [ht, Nat.add_mod, Nat.mod_eq_zero_of_dvd hrD, zero_add, Nat.mod_mod,
    Nat.mod_eq_of_lt ha] at hm
  have hdiv : 2*v / a < 2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < a)).mpr (by omega)
  have hde := Nat.mod_add_div (2*v) a
  rw [hm] at hde
  have quotient : 2*v/a = 1 := by
    have hnz : 2*v/a ≠ 0 := by
      intro hz
      rw [hz,mul_zero,add_zero] at hde
      omega
    exact le_antisymm (Nat.lt_succ_iff.mp hdiv) (Nat.pos_of_ne_zero hnz)
  rw [quotient,mul_one] at hde
  exact (Nat.le_succ a).trans_eq (by simpa only [Nat.add_comm 1] using hde)

def firstRow (p e : ℕ) : ℕ := p^e * midpoint p e

/-- Sharp row-size constraint for a prescribed positive prime-power demand. -/
theorem first_row_lower {p e n : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hn : 0 < n)
    (hval : n.factorization p = e)
    (hc : e ≤ (carryPositions p (Nat.log p (2*n)) n).card) :
    firstRow p e ≤ n := by
  have hd : p^e ∣ n := hval ▸ Nat.ordProj_dvd n p
  obtain ⟨c,rfl⟩ := hd
  have hcard := hc.trans (prefix_card_bound (show 2 ≤ p from hp.two_le))
  have hlog : 2*e ≤ Nat.log p (2*(p^e*c)) := by omega
  have hsize := (Nat.pow_le_pow_right hp.pos hlog).trans
    (Nat.pow_log_le_self p (mul_ne_zero (by decide) hn.ne'))
  rw [show 2*e=e+e by omega, pow_add,
    show 2*(p^e*c)=p^e*(2*c) by ring] at hsize
  have hcof := le_of_mul_le_mul_left hsize (Nat.pow_pos hp.pos)
  have hmid := midpoint_eq (e:=e) (hp.odd_of_ne_two ho)
  have hstep : midpoint p e ≤ c := by omega
  exact Nat.mul_le_mul_left _ hstep

theorem first_row_attains {p e : ℕ} (hp : p.Prime) (ho : p ≠ 2) (he : 0 < e) :
    0 < firstRow p e ∧ (firstRow p e).factorization p = e ∧
      e ≤ (carryPositions p (Nat.log p (2*firstRow p e)) (firstRow p e)).card := by
  have hodd := hp.odd_of_ne_two ho
  have hm := midpoint_carries hp.two_le hodd he
  have hq := (mem_fullCarryResidues.mp hm).1
  have heq := midpoint_eq (e:=e) hodd
  have hq0 : 0 < midpoint p e := by omega
  have hpow : 0 < p^e := Nat.pow_pos hp.pos
  have hm0 : 0 < firstRow p e := Nat.mul_pos hpow hq0
  have hnd : ¬ p ∣ midpoint p e := by
    intro hd
    have hz := (mem_fullCarryResidues.mp hm).2 1 (mem_Icc.mpr ⟨le_rfl,he⟩)
    rw [pow_one, Nat.mod_eq_zero_of_dvd hd, mul_zero] at hz
    exact Nat.not_le_of_lt hp.pos hz
  have hval : (firstRow p e).factorization p = e := by
    unfold firstRow
    rw [Nat.factorization_mul hpow.ne' hq0.ne', Finsupp.add_apply,
      Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  have hpref : e ≤ (carryPositions p (2*e) (firstRow p e)).card :=
    (shortest_prefix_iff hp.two_le).mpr (by simpa only [Nat.mod_eq_of_lt hq] using hm)
  have hdl : 2*e ≤ Nat.log p (2*firstRow p e) := by
    apply Nat.le_log_of_pow_le hp.one_lt
    rw [firstRow, show 2*e=e+e by omega, pow_add,
      show 2*(p^e*midpoint p e)=p^e*(2*midpoint p e) by ring, heq]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  refine ⟨hm0,hval,hpref.trans (card_le_card ?_)⟩
  intro r hr
  obtain ⟨h1,h2,hc⟩ := mem_carryPositions.mp hr
  exact mem_carryPositions.mpr ⟨h1,h2.trans hdl,hc⟩

/-- The row at base 23 has three carries even though the endpoint one above it
has just one upper-half digit. -/
theorem propagation_example :
    (carryPositions 23 6 (firstRow 23 3)) = {4,5,6} ∧
    (Icc 1 (Nat.log 23 (firstRow 23 3 + 1))).filter
      (fun i => 23 ≤ 2 * (((firstRow 23 3 + 1) / 23^i)%23)) = {3} := by
  decide +kernel

#print axioms prefix_card_bound
#print axioms shortest_prefix_iff
#print axioms midpoint_carries
#print axioms first_row_lower
#print axioms first_row_attains
#print axioms propagation_example

end Erdos396CarryBlocks
