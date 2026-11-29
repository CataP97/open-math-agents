import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1
import ReservedTernary
import Row47Caps
import ChargeBonus

/-! The small reciprocal charges force the Mersenne terminal 127 in the 47 row. -/

namespace Erdos1052SingletonTerminals

open Finset

theorem forces_127 {R : Finset ℕ} {p : ℕ}
    (pp : p.Prime) (big : 20000 < p) (pm : p%3=2)
    (pr : ∀r ∈ R,r.Prime ∧ 53 ≤ r ∧ r ∉ ({7,17,23,31,47,67,83,331,661}:Finset ℕ))
    (bal : (2^p+1)*(∏r ∈ R,(r+1))=2^(p-15)*34263*(∏r ∈ R,r)) :
    127 ∈ R ∧ ∀ t ∈ R,¬t ∣ 127+1 := by
  classical
  have primes (r : ℕ) (hr : r ∈ R) : r.Prime ∧ 3 < r := by
    refine ⟨(pr r hr).1,?_⟩
    have := (pr r hr).2.1
    omega
  have pp47 : (47:ℕ).Prime := by decide
  have qout : 47 ∉ R := by intro h; have := (pr 47 h).2.1; omega
  have led := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1.singleton_ledger (q:=47) (b:=6) (show 0 < 2^p+1 by positivity) pp47 primes bal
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
  have uniq := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1.unique_parent (R:=R) (c:=34263) (D:=2^p+1) (k:=p-15)
    (fun r hr => by
      obtain ⟨rp,lo,_⟩ := pr r hr
      have co3 := (Nat.coprime_primes rp Nat.prime_three).mpr (by omega)
      have co47 := (Nat.coprime_primes rp pp47).mpr (by omega)
      have co : Nat.Coprime r 34263 := (co3.pow_right 6).mul_right co47
      exact ⟨rp,by omega,rp.coprime_iff_not_dvd.mp co⟩)
    (by decide) (by positivity) bal
  let E := R.filter (fun r => ¬∃ t ∈ R,t ∣ r+1)
  have sub : E ⊆ R := Finset.filter_subset _ _
  have term (r : ℕ) (hr : r ∈ E) (t : ℕ) (ht : t ∈ R) : ¬t ∣ r+1 :=
    fun d => (Finset.mem_filter.mp hr).2 ⟨t,ht,d⟩
  have child (r : ℕ) (hr : r ∈ R \ E) : ∃ t ∈ R,t ∣ r+1 := by
    by_contra missing
    obtain ⟨mem,no⟩ := Finset.mem_sdiff.mp hr
    exact no (Finset.mem_filter.mpr ⟨mem,missing⟩)
  suffices mem : 127 ∈ E from ⟨sub mem,term 127 mem⟩
  by_contra no127
  obtain ⟨z,zR,zbig,budget⟩ := reserve_four pp big pm primes bal
  obtain ⟨w,charge,cap,w53,w71,w107,w191,w281⟩ := refined_caps R E sub primes child uniq
  have small (r : ℕ) (hr : r ∈ E) (bound : r ≤ 300) :
      r ∈ ({53,71,107,127,191,281}:Finset ℕ) := by
    obtain ⟨rp,lo,clear⟩ := pr r (sub hr)
    have od := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1.terminal_odd_part (fun t ht => (pr t ht).1) (sub hr) (term r hr) bal
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1.table47 ⟨r,by omega⟩ lo rp clear od
  let F := (E.erase z).filter (fun r => 47 ∣ r+1)
  have fs : F ⊆ E.erase z := Finset.filter_subset _ _
  have past : E.erase z ⊆ E := Finset.erase_subset _ _
  have qsum : (∑ r ∈ R,(r+1).factorization 47) ≤ 1 := by
    have l := led 47
    norm_num [qout] at l
    omega
  have cardF : F.card ≤ 1 := by
    have unit (r : ℕ) (hr : r ∈ F) : 1 ≤ (r+1).factorization 47 :=
      pp47.factorization_pos_of_dvd (Nat.succ_ne_zero r) (Finset.mem_filter.mp hr).2
    have l := Finset.sum_le_sum unit
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at l
    have upper := Finset.sum_le_sum_of_subset_of_nonneg
      (f:=fun r : ℕ => (r+1).factorization 47) (fs.trans (past.trans sub)) (by simp)
    omega
  have capF : (∑ r ∈ F,w r) ≤ 27/5000 := by
    calc
      _ ≤ ∑ _ ∈ F,(27/5000:ℚ) := by
        apply Finset.sum_le_sum
        intro r hr
        have er := past (fs hr)
        have paid := (Finset.mem_filter.mp hr).2
        by_cases bound : r ≤ 300
        · have opts := small r er bound
          simp only [Finset.mem_insert,Finset.mem_singleton] at opts
          rcases opts with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w281 | norm_num at paid
        · have rg : (375:ℚ) ≤ r := by exact_mod_cast paid47_range (pr r (sub er)).1 (by omega) paid
          have le : 2/((r:ℚ)-1) ≤ 27/5000 := by
            apply (div_le_iff₀ (by linarith)).mpr
            linarith
          exact (cap r er).trans le
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
        have n : (F.card:ℚ) ≤ 1 := by exact_mod_cast cardF
        nlinarith
  let G := E.erase z \ F
  have gs : G ⊆ E.erase z := Finset.sdiff_subset
  have gq (r : ℕ) (hr : r ∈ G) : ¬47 ∣ r+1 := by
    intro h
    obtain ⟨mem,no⟩ := Finset.mem_sdiff.mp hr
    exact no (Finset.mem_filter.mpr ⟨mem,h⟩)
  let P := G.filter (fun r => ¬3 ∣ r+1)
  have ps : P ⊆ G := Finset.filter_subset _ _
  have pure (r : ℕ) (hr : r ∈ P) : ∃ e : ℕ, 13 ≤ e ∧ r+1=2^e := by
    have er := past (gs (ps hr))
    have np3 := (Finset.mem_filter.mp hr).2
    have nq := gq r (ps hr)
    have bigr : 201 ≤ r := by
      by_contra! low
      have opts := small r er (by omega)
      simp only [Finset.mem_insert,Finset.mem_singleton] at opts
      rcases opts with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact no127 er | omega
    refine OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1.pure_exponent (pr r (sub er)).1 bigr np3 (fun t tp t3 d => ?_)
    rcases source (sub er) tp t3 d with eq|inside
    · exact nq (eq ▸ d)
    · exact term r er t inside d
  have capP : (∑r ∈ P,w r) ≤ 1/1024 := by
    apply le_trans _ (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1.pure_tail P pure)
    apply Finset.sum_le_sum
    intro r hr
    have er := past (gs (ps hr))
    have rg : (3:ℚ) ≤ r := by exact_mod_cast (primes r (sub er)).2.le
    apply (cap r er).trans
    apply (div_le_div_iff₀ (by linarith) (by positivity)).mpr
    linarith
  let T := G \ P
  have ts : T ⊆ G := Finset.sdiff_subset
  have pay3 (r : ℕ) (hr : r ∈ T) : 3 ∣ r+1 := by
    by_contra no
    obtain ⟨mem,never⟩ := Finset.mem_sdiff.mp hr
    exact never (Finset.mem_filter.mpr ⟨mem,no⟩)
  have tr : T ⊆ R.erase z := by
    intro r hr
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp (gs (ts hr))
    exact Finset.mem_erase.mpr ⟨ne,sub mem⟩
  have tBudget : (∑ r ∈ T,(r+1).factorization 3) ≤ 4 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun r : ℕ => (r+1).factorization 3) tr (by simp)).trans budget
  have a53 : 3 ≤ (54:ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  have a71 : 2 ≤ (72:ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  have a107 : 3 ≤ (108:ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  have capT : (∑ r ∈ T,w r) ≤ 37/1000 := by
    apply ternary_four_units T w (fun r => (r+1).factorization 3) tBudget
      (fun _ => a53) (fun _ => a71)
    intro r hr
    have er := past (gs (ts hr))
    have v3 : (1:ℚ) ≤ (r+1).factorization 3 := by
      exact_mod_cast Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero r) (pay3 r hr)
    have bonus53 : (0:ℚ) ≤ (if r=53 then 41/10000 else 0) := by split <;> norm_num
    have bonus71 : (0:ℚ) ≤ (if r=71 then 1/200 else 0) := by split <;> norm_num
    by_cases large : 251 ≤ r
    · have ge : (251:ℚ) ≤ r := by exact_mod_cast large
      have small : 2/((r:ℚ)-1) ≤ 1/125 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      linarith [(cap r er).trans small]
    have opts := small r er (by omega)
    simp only [Finset.mem_insert,Finset.mem_singleton] at opts
    rcases opts with rfl|rfl|rfl|rfl|rfl|rfl
    · have h : (3:ℚ) ≤ (54:ℕ).factorization 3 := by exact_mod_cast a53
      norm_num
      linarith
    · have h : (2:ℚ) ≤ (72:ℕ).factorization 3 := by exact_mod_cast a71
      norm_num
      linarith
    · have h : (3:ℚ) ≤ (108:ℕ).factorization 3 := by exact_mod_cast a107
      norm_num
      linarith
    · exact (no127 er).elim
    · linarith
    · omega
  have zsplit : (∑r ∈ E,w r) ≤ (∑r ∈ E.erase z,w r)+1/10000 := by
    by_cases hz : z ∈ E
    · rw [←Finset.sum_erase_add (f:=w) E hz]
      have h : (20001:ℚ) ≤ z := by exact_mod_cast (show 20001 ≤ z by omega)
      have le : 2/((z:ℚ)-1) ≤ 1/10000 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      linarith [(cap z hz).trans le]
    · rw [Finset.erase_eq_of_notMem hz]
      linarith
  have split : (∑ r ∈ E.erase z,w r) = (∑ r ∈ T,w r)+(∑ r ∈ P,w r)+(∑ r ∈ F,w r) := by
    rw [←Finset.sum_sdiff fs (f:=w),←Finset.sum_sdiff ps (f:=w)]
  have low := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1.loss_lower (v:=15) (c:=34263) (by omega)
    (by omega) (by decide) bal
  linarith [row47_gap]

end Erdos1052SingletonTerminals

#print axioms Erdos1052SingletonTerminals.forces_127
