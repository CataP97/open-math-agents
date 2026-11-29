import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! Transfer divisibility at odd-multiple powers to the unitary balance. -/

namespace Erdos1052CoreVeto

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem prime_no_two {p : ℕ} (hp : p.Prime) (hp2 : p≠2) : ¬p∣2 :=
  fun h => ((Nat.dvd_prime Nat.prime_two).mp h).elim hp.ne_one hp2

private theorem simple_exp {n z q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z)
    (hq : q∈n.primeFactors) (hq2 : q≠2) (hqz : q≠z) :
    n.factorization q=1 := by
  have hp := Nat.prime_of_mem_primeFactors hq
  have hL := (hp.dvd_iff_one_le_factorization hn.2.ne').mp (Nat.dvd_of_mem_primeFactors hq)
  by_contra! hNot
  have hDvd := (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega : 2≤n.factorization q)
  exact hqz ((hRep q).mp ⟨hp,hq2,hDvd⟩)

private theorem prime_mem_of_two_mul {n p : ℕ} (hn : 0<n)
    (hp : p.Prime) (hp2 : p≠2) (hP : p∣2*n) : p∈n.primeFactors :=
  hp.mem_primeFactors ((hp.dvd_mul.mp hP).resolve_left (prime_no_two hp hp2)) hn.ne'

private theorem source_dvd_balance {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q∈n.primeFactors) (hDiv : p∣1+q^n.factorization q) : p∣2*n := by
  have hAll := hDiv.trans (dvd_prod_of_mem (fun r => 1+r^n.factorization r) hq)
  rwa [prod_eq_two_mul hn] at hAll

private theorem source_of_residue {n s d p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : s.Prime) (hd : 0<d) (hRes : n.factorization s%(2*d)=d) (hSeed : p∣s^d+1) :
    p∣2*n := by
  let e := n.factorization s
  have hE : e%(2*d)=d := hRes
  have he : 1≤e := hd.trans_le (hE ▸ Nat.mod_le e (2*d))
  have hMem : s∈n.primeFactors :=
    hs.mem_primeFactors ((hs.dvd_iff_one_le_factorization hn.2.ne').mpr he) hn.2.ne'
  apply source_dvd_balance hn hMem
  have hExp : e=d*(2*(e/(2*d))+1) := by
    have hDecomp := Nat.mod_add_div e (2*d)
    rw [hE] at hDecomp
    calc e = d+(2*d)*(e/(2*d)) := hDecomp.symm
         _ = _ := by ring
  have hOdd : Odd (2*(e/(2*d))+1) := ⟨_,rfl⟩
  change p∣1+s^e
  rw [hExp,add_comm,pow_mul]
  exact hSeed.trans (by
    simpa only [one_pow] using hOdd.nat_add_dvd_pow_add_pow (x := s^d) (y := 1))

theorem prime_of_residue {n s d p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : s.Prime) (hd : 0<d) (hRes : n.factorization s%(2*d)=d)
    (hp : p.Prime) (hp2 : p≠2) (hSeed : p∣s^d+1) :
    p∈n.primeFactors :=
  prime_mem_of_two_mul hn.2 hp hp2 (source_of_residue hn hs hd hRes hSeed)

theorem prime_of_successor {n z p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ r : ℕ, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=z)
    (hq : q∈n.primeFactors) (hq2 : q≠2) (hqz : q≠z)
    (hp : p.Prime) (hp2 : p≠2) (hSeed : p∣q+1) :
    p∈n.primeFactors := by
  apply prime_mem_of_two_mul hn.2 hp hp2
  apply source_dvd_balance hn hq
  simpa [simple_exp hn hRep hq hq2 hqz,add_comm] using hSeed

private theorem square_impossible {n z p : ℕ}
    (hRep : ∀ r : ℕ, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=z)
    (hp : p.Prime) (hp2 : p≠2) (hpz : p≠z) (hSq : p^2∣2*n) : False := by
  have hC := (hp.coprime_iff_not_dvd.mpr (prime_no_two hp hp2)).pow_left 2
  exact hpz ((hRep p).mp ⟨hp,hp2,hC.dvd_of_dvd_mul_left hSq⟩)

theorem residue_square_conflict {n z s p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ r : ℕ, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=z)
    (hs : s.Prime) (hd : 0<d) (hRes : n.factorization s%(2*d)=d)
    (hp : p.Prime) (hp2 : p≠2) (hpz : p≠z) (hSeed : p^2∣s^d+1) : False :=
  square_impossible hRep hp hp2 hpz (source_of_residue hn hs hd hRes hSeed)

theorem successor_square_conflict {n z q p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ r : ℕ, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=z)
    (hq : q∈n.primeFactors) (hq2 : q≠2) (hqz : q≠z)
    (hp : p.Prime) (hp2 : p≠2) (hpz : p≠z) (hSeed : p^2∣q+1) : False := by
  apply square_impossible hRep hp hp2 hpz
  apply source_dvd_balance hn hq
  simpa [simple_exp hn hRep hq hq2 hqz,add_comm] using hSeed

theorem two_successor_conflict {n z q r p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ s : ℕ, s.Prime ∧ s≠2 ∧ s^2∣n ↔ s=z)
    (hq : q∈n.primeFactors) (hr : r∈n.primeFactors)
    (hq2 : q≠2) (hqz : q≠z) (hr2 : r≠2) (hrz : r≠z) (hne : q≠r)
    (hp : p.Prime) (hp2 : p≠2) (hpz : p≠z) (hQ : p∣q+1) (hR : p∣r+1) : False := by
  let G (s : ℕ) := 1+s^n.factorization s
  have hQ' : p∣G q := by simpa [G,simple_exp hn hRep hq hq2 hqz,add_comm] using hQ
  have hR' : p∣G r := by simpa [G,simple_exp hn hRep hr hr2 hrz,add_comm] using hR
  have hErase := hR'.trans (dvd_prod_of_mem G (mem_erase.mpr ⟨hne.symm,hr⟩))
  have hSq : p^2∣∏ s ∈ n.primeFactors, G s := by
    rw [←prod_erase_mul n.primeFactors G hq,pow_two]
    exact Nat.mul_dvd_mul hErase hQ'
  change p^2∣∏ s ∈ n.primeFactors, (1+s^n.factorization s) at hSq
  rw [prod_eq_two_mul hn] at hSq
  exact square_impossible hRep hp hp2 hpz hSq

#print axioms Erdos1052CoreVeto.prime_of_residue
#print axioms Erdos1052CoreVeto.two_successor_conflict

end Erdos1052CoreVeto
