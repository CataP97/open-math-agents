import FermatSuffix

/-! Specialize the arithmetic alternatives to the source relation of the merged reduction. -/

namespace Erdos1052FermatSuffix

open Finset Relation

def Source (n u v : ℕ) : Prop :=
  v∈n.primeFactors.erase 2 ∧ n.factorization v=1 ∧ u∣v+1 ∧ 2*u≤v+1

private def Tagged (n u v : ℕ) : Prop := (u.Prime ∧ u≠2) ∧ Source n u v

private theorem target_prime {n u v : ℕ} (edge : Source n u v) : v.Prime ∧ v≠2 :=
  ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase edge.1),(Finset.mem_erase.mp edge.1).1⟩

private theorem tagged_walk {n p q : ℕ} (pr : p.Prime ∧ p≠2)
    (walk : ReflTransGen (Source n) p q) :
    ReflTransGen (Tagged n) p q ∧ q.Prime ∧ q≠2 := by
  induction walk with
  | refl => exact ⟨.refl,pr⟩
  | tail _ edge ih => exact ⟨ih.1.tail ⟨ih.2,edge⟩,target_prime edge⟩

private theorem untag {n p q : ℕ} (path : ReflTransGen (Tagged n) p q) :
    ReflTransGen (Source n) p q := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih => exact ih.tail edge.2

theorem source_walk_monotone {n p q : ℕ} (hp : 1≤p) (walk : ReflTransGen (Source n) p q) :
    p≤q := by
  induction walk with
  | refl => exact le_rfl
  | tail _ edge ih =>
    have := edge.2.2.2
    omega

theorem marked_source_alternatives {n a z p q : ℕ} (form : ordCompl[2] a=1)
    (zlo : 2*a+1≤z) (plo : 4*z-1≤p) (first : Source n z p)
    (walk : ReflTransGen (Source n) p q) (last : 4*a∣q-1) :
    16*a^2+4*a+1≤q ∨ ∃ u v d, ReflTransGen (Source n) z u ∧ Source n u v ∧
      ReflTransGen (Source n) v q ∧ d.Prime ∧ d≠2 ∧ u*d∣v+1 := by
  classical
  by_cases firstPure : Pure z p
  · have tagged := (tagged_walk (target_prime first) walk).1
    rcases split_walk tagged (fun h => h.1.1.odd_of_ne_two h.1.2)
        (fun h => h.2.2.2.2) with pure | ⟨u,v,before,edge,extra,after⟩
    · exact Or.inl (marked_pure_chain form zlo plo firstPure pure last)
    · obtain ⟨d,dp,d2,divisor⟩ := mixed_odd_factor edge.2.2.2.1 extra
      exact Or.inr ⟨u,v,d,(ReflTransGen.single first).trans (untag before),
        edge.2,untag after,dp,d2,divisor⟩
  · obtain ⟨d,dp,d2,divisor⟩ := mixed_odd_factor first.2.2.1 firstPure
    exact Or.inr ⟨z,p,d,.refl,first,walk,dp,d2,divisor⟩

theorem odd_divisor_in_support {n a u v d : ℕ} (edge : Source n u v)
    (dp : d.Prime) (d2 : d≠2) (dvd : d∣v+1)
    (bal : (2^a+1)*(∏ r∈n.primeFactors.erase 2,(1+r^n.factorization r))=2*n) :
    d∈n.primeFactors.erase 2 := by
  have drv : d∣1+v^n.factorization v := by simpa [edge.2.1,Nat.add_comm] using dvd
  have dprod := drv.trans (Finset.dvd_prod_of_mem (fun r : ℕ => 1+r^n.factorization r) edge.1)
  have d2n : d∣2*n := bal ▸ dprod.mul_left (2^a+1)
  have dn := (dp.dvd_mul.mp d2n).resolve_left
    (fun div => d2 ((Nat.prime_dvd_prime_iff_eq dp Nat.prime_two).mp div))
  have hn := (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase edge.1)).2.2
  exact Finset.mem_erase.mpr ⟨d2,Nat.mem_primeFactors.mpr ⟨dp,dn,hn⟩⟩

theorem no_second_three_supplier {n a u v : ℕ} (five : 5∈n.primeFactors.erase 2)
    (e5 : n.factorization 5=1) (e3 : n.factorization 3=1) (v5 : 5<v) (edge : Source n u v)
    (bal : (2^a+1)*(∏ r∈n.primeFactors.erase 2,(1+r^n.factorization r))=2*n) : ¬3∣v+1 := by
  intro dv
  have sub : ({5,v}:Finset ℕ) ⊆ n.primeFactors.erase 2 :=
    Finset.insert_subset five (Finset.singleton_subset_iff.mpr edge.1)
  have prod := Finset.prod_dvd_prod_of_subset _ _ (fun r : ℕ => 1+r^n.factorization r) sub
  rw [Finset.prod_pair v5.ne,e5,edge.2.1,pow_one,pow_one] at prod
  have dv' : 3∣1+v := (Nat.add_comm v 1) ▸ dv
  have nine : 9 ∣ (1+5)*(1+v) := Nat.mul_dvd_mul (by decide : 3∣1+5) dv'
  have two : 9∣2*n := bal ▸ (nine.trans prod).mul_left (2^a+1)
  have nn := (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase edge.1)).2.2
  have dn := (show Nat.Coprime 9 2 by decide).dvd_of_dvd_mul_left two
  have strong := (Nat.prime_three.pow_dvd_iff_le_factorization nn).mp (show 3^2∣n from dn)
  omega

theorem marked_support_alternatives {n a z p q : ℕ} (form : ordCompl[2] a=1)
    (zlo : 2*a+1≤z) (zBig : 5<z) (plo : 4*z-1≤p) (first : Source n z p)
    (walk : ReflTransGen (Source n) p q) (last : 4*a∣q-1)
    (five : 5∈n.primeFactors.erase 2) (e5 : n.factorization 5=1) (e3 : n.factorization 3=1)
    (bal : (2^a+1)*(∏ r∈n.primeFactors.erase 2,(1+r^n.factorization r))=2*n) :
    16*a^2+4*a+1≤q ∨ ∃ u v d, ReflTransGen (Source n) z u ∧ Source n u v ∧
      ReflTransGen (Source n) v q ∧ d∈n.primeFactors.erase 2 ∧ 3<d ∧ u*d∣v+1 := by
  rcases marked_source_alternatives form zlo plo first walk last with bound|⟨u,v,d,left,edge,right,dp,d2,div⟩
  · exact Or.inl bound
  have zv := source_walk_monotone (by omega : 1≤z) (left.tail edge)
  have dv : d∣v+1 := (dvd_mul_left d u).trans div
  have d3 : d≠3 := by
    rintro rfl
    exact no_second_three_supplier five e5 e3 (by omega) edge bal dv
  have dmin := dp.two_le
  exact Or.inr ⟨u,v,d,left,edge,right,odd_divisor_in_support edge dp d2 dv bal,by omega,div⟩

end Erdos1052FermatSuffix

#print axioms Erdos1052FermatSuffix.marked_source_alternatives
#print axioms Erdos1052FermatSuffix.marked_support_alternatives
