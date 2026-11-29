import Mathlib

/-! Bound roots of a fixed nonzero discriminant by gcd classes. -/

namespace Erdos101IntegralEllipses

open Finset

def squareRootsNeg (N A : ℕ) : Finset ℕ :=
  (range N).filter (fun x => N∣x^2+A)

private theorem root_facts {N A r u : ℕ} (hr : r∈squareRootsNeg N A) (hu : u∈squareRootsNeg N A) :
    let d := Int.gcd (N:ℤ) ((u:ℤ)-r)
    d∣N ∧ (d:ℤ)∣(u:ℤ)-r ∧ N/d∣u+r := by
  have hr' : N∣r^2+A := (mem_filter.mp hr).2
  have hu' : N∣u^2+A := (mem_filter.mp hu).2
  have huInt : (N:ℤ)∣(u:ℤ)^2+A := by exact_mod_cast hu'
  have hrInt : (N:ℤ)∣(r:ℤ)^2+A := by exact_mod_cast hr'
  have expand : (u:ℤ)^2+A-((r:ℤ)^2+A)=((u:ℤ)-r)*((u:ℤ)+r) := by ring
  have prod : (N:ℤ)∣((u:ℤ)-r)*((u:ℤ)+r) := expand ▸ Int.dvd_sub huInt hrInt
  let d := Int.gcd (N:ℤ) ((u:ℤ)-r)
  have dN : d∣N := by
    have h : (d:ℤ)∣(N:ℤ) := Int.gcd_dvd_left (N:ℤ) ((u:ℤ)-r)
    exact Int.natCast_dvd_natCast.mp h
  have dPos : 0 < d := by
    have Npos : 0 < N := Nat.zero_lt_of_lt (mem_range.mp (mem_filter.mp hu).1)
    exact Int.gcd_pos_of_ne_zero_left _ (by exact_mod_cast Npos.ne')
  have multiple : (N:ℤ) ∣ (d:ℤ)*((u:ℤ)+r) := Int.dvd_gcd_mul_iff_dvd_mul.mpr prod
  have divis : N∣d*(u+r) := by exact_mod_cast multiple
  have eq : d*(N/d)=N := by rw [Nat.mul_comm, Nat.div_mul_cancel dN]
  refine ⟨dN,Int.gcd_dvd_right _ _,?_⟩
  exact Nat.dvd_of_mul_dvd_mul_left dPos (eq.symm ▸ divis)

private theorem gcd_bounded {N A u r d : ℕ} (hr : N∣r^2+A)
    (dN : d∣N) (du : (d:ℤ)∣(u:ℤ)-r) (dv : N/d∣u+r) :
    d.gcd (N/d) ∣ 2*A := by
  let g := d.gcd (N/d)
  have g1 : g∣d := Nat.gcd_dvd_left _ _
  have g2 : g∣N/d := Nat.gcd_dvd_right _ _
  have sum : g∣u+r := g2.trans dv
  have diff : (g:ℤ)∣(u:ℤ)-r := (by exact_mod_cast g1 : (g:ℤ)∣(d:ℤ)).trans du
  have sumInt : (g:ℤ)∣(u:ℤ)+r := by exact_mod_cast sum
  have twoR : g∣2*r := by
    have eq : ((u:ℤ)+r)-((u:ℤ)-r)=2*(r:ℤ) := by ring
    exact_mod_cast (eq ▸ Int.dvd_sub sumInt diff)
  have times : g∣2*(r^2+A) := dvd_mul_of_dvd_right (g1.trans (dN.trans hr)) 2
  have twice : g∣2*r^2 := by
    have eq : 2*r^2=2*r*r := by ring
    rw [eq]
    exact dvd_mul_of_dvd_left twoR r
  have result := Nat.dvd_sub times twice
  have eq : 2*(r^2+A)-2*r^2=2*A := by omega
  exact eq ▸ result

def residueLabel (N r u : ℕ) : ℕ×ℕ :=
  let d := Int.gcd (N:ℤ) ((u:ℤ)-r)
  (d,u/(d.lcm (N/d)))

theorem square_residue_card {N A : ℕ} (Apos : 0 < A) :
    (squareRootsNeg N A).card ≤ N.divisors.card*(2*A) := by
  classical
  let R := squareRootsNeg N A
  by_cases empty : R.Nonempty
  · obtain ⟨r,hr⟩ := empty
    have Npos : 0 < N := Nat.zero_lt_of_lt (mem_range.mp (mem_filter.mp hr).1)
    have inside : Set.MapsTo (residueLabel N r) (R : Set ℕ)
        (N.divisors ×ˢ range (2*A) : Finset (ℕ×ℕ)) := by
      intro u hu
      let d := Int.gcd (N:ℤ) ((u:ℤ)-r)
      obtain ⟨dN,du,dv⟩ := root_facts hr hu
      have dpos : 0 < d := Nat.pos_of_dvd_of_pos dN Npos
      have qpos : 0 < N/d := Nat.div_pos (Nat.le_of_dvd Npos dN) dpos
      have lpos : 0 < d.lcm (N/d) := Nat.lcm_pos dpos qpos
      have product : d.gcd (N/d)*d.lcm (N/d)=N := by
        rw [Nat.gcd_mul_lcm,Nat.mul_comm d,Nat.div_mul_cancel dN]
      have cap := Nat.le_of_dvd (show 0 < 2*A by omega)
        (gcd_bounded (mem_filter.mp hr).2 dN du dv)
      have small : u/(d.lcm (N/d)) < d.gcd (N/d) := by
        apply (Nat.div_lt_iff_lt_mul lpos).mpr
        rw [product]
        exact mem_range.mp (mem_filter.mp hu).1
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dN,Npos.ne'⟩,mem_range.mpr (small.trans_le cap)⟩
    have inj : Set.InjOn (residueLabel N r) (R : Set ℕ) := by
      intro u hu v hv eq
      let d := Int.gcd (N:ℤ) ((u:ℤ)-r)
      let l := d.lcm (N/d)
      have first : d=Int.gcd (N:ℤ) ((v:ℤ)-r) := congrArg Prod.fst eq
      have second := congrArg Prod.snd eq
      change u/l=v/(Nat.lcm (Int.gcd (N:ℤ) ((v:ℤ)-r)) (N/Int.gcd (N:ℤ) ((v:ℤ)-r))) at second
      rw [←first] at second
      obtain ⟨_,du,dv⟩ := root_facts hr hu
      obtain ⟨_,eu,ev⟩ := root_facts hr hv
      change (d:ℤ)∣(u:ℤ)-r at du
      change N/d∣u+r at dv
      rw [←first] at eu ev
      have h1 := Int.dvd_sub eu du
      have e1 : (v:ℤ)-r-((u:ℤ)-r)=(v:ℤ)-u := by ring
      rw [e1] at h1
      have castEv : ((N/d:ℕ):ℤ)∣(v:ℤ)+r := by
        simpa only [Int.natCast_add] using (Int.natCast_dvd_natCast.mpr ev)
      have castDv : ((N/d:ℕ):ℤ)∣(u:ℤ)+r := by
        simpa only [Int.natCast_add] using (Int.natCast_dvd_natCast.mpr dv)
      have h2 := Int.dvd_sub castEv castDv
      have e2 : (v:ℤ)+r-((u:ℤ)+r)=(v:ℤ)-u := by ring
      rw [e2] at h2
      have dl : (l:ℤ)∣(v:ℤ)-u := by
        apply Int.natAbs_dvd_natAbs.mp
        rw [Int.natAbs_natCast]
        have h1n := Int.natAbs_dvd_natAbs.mpr h1
        have h2n := Int.natAbs_dvd_natAbs.mpr h2
        rw [Int.natAbs_natCast] at h1n h2n
        exact Nat.lcm_dvd h1n h2n
      have modEq := Nat.modEq_iff_dvd.mpr dl
      have firstDecomp := Nat.div_add_mod u l
      rw [second,show u%l=v%l from modEq,Nat.div_add_mod] at firstDecomp
      exact firstDecomp.symm
    have result := card_le_card_of_injOn (residueLabel N r) inside inj
    simpa only [card_product,card_range] using result
  · have no : R=∅ := Finset.not_nonempty_iff_eq_empty.mp empty
    change R.card ≤ _
    simp [no]

end Erdos101IntegralEllipses

#print axioms Erdos101IntegralEllipses.square_residue_card
