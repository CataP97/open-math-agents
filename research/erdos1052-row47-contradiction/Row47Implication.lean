import PathAdmissible
import PathProfileData
import ReservedTernary

/-! The residual row with numerator 34263 has no solution above the seed floor. -/

namespace Erdos1052Row47Paths

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1
  (transport pure_exponent pure_tail price)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1
  (singleton_ledger terminal_odd_part loss_lower)
open Erdos1052SingletonTerminals (reserve_four)

/-- The successor multiplicity is at most one by the prime ledger. -/
lemma unique_parent {R : Finset ℕ} {D k c : ℕ}
    (pr : ∀ r ∈ R, r.Prime ∧ 2 < r ∧ ¬ r ∣ c)
    (hc : 0 < c) (hD : 0 < D)
    (bal : D * (∏ r ∈ R, (r+1)) = 2^k*c*(∏ r ∈ R,r)) :
    ∀ r ∈ R, ∀ i ∈ R, ∀ j ∈ R, r ∣ i+1 → r ∣ j+1 → i=j := by
  classical
  intro r hr i hi j hj di dj
  by_contra ne
  obtain ⟨rp,r2,rc⟩ := pr r hr
  have nn : ∀ q∈R, q≠0 := fun q hq => (pr q hq).1.ne_zero
  have ledger := congrArg (fun m : ℕ => m.factorization r) bal
  change (D*(∏q∈R,(q+1))).factorization r = (2^k*c*(∏q∈R,q)).factorization r at ledger
  rw [Nat.factorization_mul hD.ne' (Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q)),
    Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr nn),
    Nat.factorization_mul (by positivity) hc.ne', Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.add_apply, Nat.factorization_prod_apply (fun q _ => Nat.succ_ne_zero q),
    Nat.factorization_prod_apply nn, Nat.factorization_eq_zero_of_not_dvd rc,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_apply] at ledger
  have sums : (∑ q∈R, q.factorization r) = 1 := by
    calc _ = ∑ q∈R, (if q=r then 1 else 0) := Finset.sum_congr rfl (fun q hq => by
           rw [(pr q hq).1.factorization]; simp [Finsupp.single_apply])
         _ = _ := by simp [hr]
  simp [show 2≠r by omega,sums] at ledger
  have vi := rp.factorization_pos_of_dvd (Nat.succ_ne_zero i) di
  have vj := rp.factorization_pos_of_dvd (Nat.succ_ne_zero j) dj
  change 0 < (i+1).factorization r at vi
  change 0 < (j+1).factorization r at vj
  have sub : ({i,j}:Finset ℕ) ⊆ R := Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => (q+1).factorization r) sub (by simp)
  rw [Finset.sum_pair ne] at h
  omega

private theorem charge_mono (L K : Finset ℕ) (sub : L ⊆ K) (q : ℕ) :
    (∑ r∈L,(r+1).factorization q) ≤ ∑ r∈K,(r+1).factorization q :=
  Finset.sum_le_sum_of_subset_of_nonneg sub (by simp)

private theorem largePaidCard {L U : Finset ℕ} (apart : Disjoint L U)
    (pay : ∀ r∈U,3∣r+1 ∨ 47∣r+1) (three : ternary (L∪U) ≤ 4) (fortySeven : other (L∪U) ≤ 1) :
    U.card ≤ paidSlack L := by
  have cnt : U.card ≤ ternary U + other U := by
    have unit (r : ℕ) (hr : r ∈ U) : 1 ≤ (r+1).factorization 3 + (r+1).factorization 47 := by
      rcases pay r hr with d | d
      · have charge : 0 < (r+1).factorization 3 :=
          Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero r) d
        omega
      · have charge : 0 < (r+1).factorization 47 :=
          (show (47:ℕ).Prime by decide).factorization_pos_of_dvd (Nat.succ_ne_zero r) d
        omega
    simpa only [ternary,other,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using Finset.sum_le_sum unit
  rw [ternary,Finset.sum_union apart] at three
  rw [other,Finset.sum_union apart] at fortySeven
  change ternary L + ternary U ≤ 4 at three
  change other L + other U ≤ 1 at fortySeven
  unfold paidSlack
  omega

private theorem potential_bound {r b : ℕ} (lo : 3 < r) :
    potential b 3 r ≤ 4/((r:ℚ)+1) := by
  apply (potential_le_generic b 3 r).trans
  have h : (3:ℚ) < r := by exact_mod_cast lo
  unfold generic
  apply (div_le_div_iff₀ (by linarith) (by positivity)).mpr
  linarith

private theorem largeCap {r d b : ℕ} (floor : d+1 ≤ r) (pos : 0<d) :
    potential b 3 r ≤ 2/(d:ℚ) := by
  apply (potential_le_generic b 3 r).trans
  have high : (d:ℚ)+1 ≤ r := by exact_mod_cast floor
  have dp : (0:ℚ) < d := by exact_mod_cast pos
  unfold generic
  apply (div_le_div_iff₀ (by linarith) dp).mpr
  linarith

set_option maxHeartbeats 3000000 in
theorem row47_implication
    (potential_table : ∀ b : Fin 5, ∀ r∈smallCandidates,
      potential b.val 3 r ≤ (scaled b.val r:ℚ)/1000000)
    (complete_profiles : ∀ L ∈ smallCandidates.powerset, ternary L ≤ 4 → other L ≤ 1 →
      2^15*(∏ r∈L,(r+1)) < 34263*(∏ r∈L,r) →
      ((∑ r∈L,(scaled (4-ternary L) r:ℚ)/1000000)+
        2*(paidSlack L:ℚ)/600+1/1024+1/10000) < threshold)
    {R : Finset ℕ} {p : ℕ}
    (pp : p.Prime) (big : 20000 < p) (pm : p%3=2)
    (pr : ∀r ∈ R,r.Prime ∧ 53 ≤ r ∧ r ∉ excluded)
    (bal : (2^p+1)*(∏r ∈ R,(r+1))=2^(p-15)*34263*(∏r ∈ R,r)) : False := by
  classical
  have primes (r : ℕ) (hr : r ∈ R) : r.Prime ∧ 3 < r := by
    refine ⟨(pr r hr).1,?_⟩
    have := (pr r hr).2.1
    omega
  have pp47 : (47:ℕ).Prime := by decide
  have no47 : 47 ∉ R := by
    intro h
    have := (pr 47 h).2.1
    omega
  have led := singleton_ledger (q:=47) (b:=6) (show 0 < 2^p+1 by positivity) pp47 primes bal
  have source {r t : ℕ} (hr : r ∈ R) (tp : t.Prime) (t3 : 3 < t) (div : t ∣ r+1) :
      t=47 ∨ t ∈ R := by
    by_cases paid : t=47
    · exact Or.inl paid
    right
    by_contra outside
    have l := led t
    simp only [if_neg (show t≠2 by omega),if_neg (show t≠3 by omega),if_neg outside,
      if_neg paid,Nat.add_zero] at l
    have s := Finset.single_le_sum (f:=fun i : ℕ => (i+1).factorization t)
      (fun _ _ => Nat.zero_le _) hr
    have live := tp.factorization_pos_of_dvd (Nat.succ_ne_zero r) div
    change 0 < (r+1).factorization t at live
    omega
  have total47 : other R ≤ 1 := by
    have l := led 47
    norm_num [no47] at l
    unfold other
    omega
  have uniq := unique_parent (R:=R) (c:=34263) (D:=2^p+1) (k:=p-15)
    (fun r hr => by
      obtain ⟨rp,lo,_⟩ := pr r hr
      have co3 := (Nat.coprime_primes rp Nat.prime_three).mpr (by omega)
      have co47 := (Nat.coprime_primes rp pp47).mpr (by omega)
      have co : Nat.Coprime r 34263 := (co3.pow_right 6).mul_right co47
      exact ⟨rp,by omega,rp.coprime_iff_not_dvd.mp co⟩)
    (by decide) (by positivity) bal
  obtain ⟨z,zR,zbig,budget⟩ := reserve_four pp big pm primes bal
  let E := R.filter (fun r => ¬∃ t ∈ R,t ∣ r+1)
  have eSub : E ⊆ R := Finset.filter_subset _ _
  have leaf {r : ℕ} (hr : r ∈ E) (t : ℕ) (ht : t ∈ R) : ¬t ∣ r+1 :=
    fun d => (Finset.mem_filter.mp hr).2 ⟨t,ht,d⟩
  have child (i : ℕ) (hi : i ∈ R \ E) : ∃ r ∈ R,r∣i+1 := by
    by_contra missing
    obtain ⟨mem,no⟩ := Finset.mem_sdiff.mp hi
    exact no (Finset.mem_filter.mpr ⟨mem,missing⟩)
  let T := E.erase z
  let F := T.filter (fun r => r=127 ∨ 3∣r+1 ∨ 47∣r+1)
  let P := T \ F
  let L := F.filter (· ≤ 600)
  let U := F \ L
  let b := 4-ternary L
  have ePast : E.erase z ⊆ R.erase z := by
    intro r hr
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hr
    exact Finset.mem_erase.mpr ⟨ne,eSub mem⟩
  have fT : F ⊆ T := Finset.filter_subset _ _
  have pT : P ⊆ T := Finset.sdiff_subset
  have lF : L ⊆ F := Finset.filter_subset _ _
  have uF : U ⊆ F := Finset.sdiff_subset
  have lPast := lF.trans (fT.trans ePast)
  have lE := lF.trans (fT.trans (Finset.erase_subset _ _))
  have fPast := fT.trans ePast
  have pE := pT.trans (Finset.erase_subset _ _)
  have tR := (Finset.erase_subset z E).trans eSub
  have fR := fT.trans tR
  have small (r : ℕ) (hr : r ∈ E) (le : r ≤ 600) : r ∈ smallCandidates := by
    obtain ⟨rp,lo,clear⟩ := pr r (eSub hr)
    have odd := terminal_odd_part (fun t ht => (pr t ht).1) (eSub hr) (leaf hr) bal
    exact small_terminal_table ⟨r,by omega⟩ lo rp clear odd
  have lCandidates : L ⊆ smallCandidates := by
    intro r hr
    exact small r (lE hr) (Finset.mem_filter.mp hr).2
  have l3 : ternary L ≤ 4 := (charge_mono L (R.erase z) lPast 3).trans budget
  have l47 : other L ≤ 1 := (charge_mono L R (lF.trans fR) 47).trans total47
  have b5 : b<5 := by dsimp [b]; omega
  have move : (∑ r∈R,cost r) ≤ ∑ r∈E,potential b 3 r := by
    apply transport R E eSub cost (potential b 3) (potential b 3)
    · intro r hr
      simpa only [ite_self] using cost_le_potential b 3 r (primes r hr).2
    · exact child
    · exact uniq
    · intro r hr i hi di
      have iL : i ∉ L := fun h => leaf (lE h) r hr di
      have smallBudget (ilo : i<20000) : (i+1).factorization 3 ≤ b := by
        have ins : insert i L ⊆ R.erase z := Finset.insert_subset_iff.mpr
          ⟨Finset.mem_erase.mpr ⟨by omega,hi⟩,lPast⟩
        have val := (charge_mono (insert i L) (R.erase z) ins 3).trans budget
        rw [Finset.sum_insert iL] at val
        change (i+1).factorization 3 + ternary L ≤ 4 at val
        dsimp [b]
        omega
      obtain ⟨grow,edge⟩ :=
        admissible_edge (primes r hr).1 (primes i hi).1 (primes r hr).2 (primes i hi).2
          (pr i hi).2.2 di (fun t tp t3 td => by
            rcases source hi tp t3 td with h | h
            · omega
            · have := (pr t h).2.1
              omega) smallBudget
      simpa only [ite_self] using potential_step (primes r hr).2 (primes i hi).2 grow edge 3
  have purePays (r : ℕ) (hr : r ∈ P) : ¬3∣r+1 ∧ ¬47∣r+1 := by
    have hm := Finset.mem_sdiff.mp hr
    exact not_or.mp (fun h => hm.2 (Finset.mem_filter.mpr ⟨hm.1,Or.inr h⟩))
  have purePowers (r : ℕ) (hr : r ∈ P) : ∃ e : ℕ, 13≤e ∧ r+1=2^e := by
    have rR := tR (pT hr)
    have rE := pE hr
    have clear := purePays r hr
    have rbig : 201 ≤ r := by
      by_contra! low
      have cases := small r rE (by omega)
      have ne : r≠127 := fun h => (Finset.mem_sdiff.mp hr).2
        (Finset.mem_filter.mpr ⟨pT hr,Or.inl h⟩)
      simp only [smallCandidates,paidCandidates,Finset.mem_insert,Finset.mem_singleton] at cases
      rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first | exact ne rfl | exact clear.1 (by decide) | omega
    apply pure_exponent (pr r rR).1 rbig clear.1
    intro t tp t3 d
    rcases source rR tp t3 d with he|inside
    · exact clear.2 (he ▸ d)
    · exact leaf rE t inside d
  have pureCap : (∑ r∈P,potential b 3 r) ≤ 1/1024 := by
    apply le_trans _ (pure_tail P purePowers)
    exact Finset.sum_le_sum (fun r hr => potential_bound (primes r (tR (pT hr))).2)
  have lU : L∪U=F := Finset.union_sdiff_of_subset lF
  have apart : Disjoint L U := Finset.disjoint_sdiff
  have large (r : ℕ) (hr : r ∈ U) : 601 ≤ r := by
    by_contra! low
    exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨uF hr,by omega⟩)
  have counts (r : ℕ) (hr : r ∈ U) : 3∣r+1 ∨ 47∣r+1 :=
    (Finset.mem_filter.mp (uF hr)).2.resolve_left (by have := large r hr; omega)
  have count := largePaidCard apart counts
    (by rw [lU]; exact (charge_mono F (R.erase z) fPast 3).trans budget)
    (by rw [lU]; exact (charge_mono F R fR 47).trans total47)
  have payCap : (∑ r∈U,potential b 3 r) ≤ 2*(paidSlack L:ℚ)/600 := by
    calc
      _ ≤ ∑ _∈U,(2/600:ℚ) := by
        apply Finset.sum_le_sum
        intro r hr
        exact largeCap (d:=600) (large r hr) (by decide)
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        have countQ : (U.card:ℚ) ≤ paidSlack L := by exact_mod_cast count
        linarith
  have zCap : (∑ r∈E,potential b 3 r) ≤ (∑ r∈E.erase z,potential b 3 r)+1/10000 := by
    by_cases he : z∈E
    · rw [←Finset.sum_erase_add (f:=potential b 3) E he]
      have cap := largeCap (b:=b) (d:=20000) (r:=z) (by omega) (by decide)
      linarith
    · rw [Finset.erase_eq_of_notMem he]
      linarith
  have lCap : (∑ r∈L,potential b 3 r) ≤ ∑ r∈L,(scaled b r:ℚ)/1000000 :=
    Finset.sum_le_sum (fun r hr => potential_table ⟨b,b5⟩ r (lCandidates hr))
  have enough := price (p:=p) (v:=15) (c:=34263) (lF.trans fR) (by omega) bal
  have finite := complete_profiles L (Finset.mem_powerset.mpr lCandidates) l3 l47 enough
  have split : (∑ r∈E.erase z,potential b 3 r) =
      (∑ r∈L,potential b 3 r)+(∑ r∈U,potential b 3 r)+(∑ r∈P,potential b 3 r) := by
    change (∑ r∈T,potential b 3 r) = _
    rw [←Finset.sum_sdiff fT (f:=potential b 3),←Finset.sum_sdiff lF (f:=potential b 3)]
    ring
  have low := loss_lower (v:=15) (c:=34263) (by omega) (by omega) (by decide) bal
  change threshold ≤ ∑ r∈R,cost r at low
  change (∑ r∈L,(scaled b r:ℚ)/1000000)+2*(paidSlack L:ℚ)/600+1/1024+1/10000 <
    threshold at finite
  linarith only [move,lCap,pureCap,payCap,zCap,split,low,finite]

end Erdos1052Row47Paths

#print axioms Erdos1052Row47Paths.row47_implication
