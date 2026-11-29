import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! Finite-depth reciprocal potentials with a bound for unseen large multipliers. -/

namespace Erdos1052Row47Paths

open Finset

def cost (r : ℕ) : ℚ := 1/((r:ℚ)+1)

def generic (r : ℕ) : ℚ := 2/((r:ℚ)-1)

def tail (r : ℕ) : ℚ := 2/(94*(r:ℚ)-2)

def multipliers (budget r : ℕ) : Finset ℕ :=
  (Ico 2 94).filter fun m =>
    m%2=0 ∧ ordCompl[2] m ∣ 81 ∧ (m*r-1).Prime ∧
      ((ordCompl[2] m ∣ 3^budget) ∨ 20000 ≤ m*r-1) ∧
      m*r-1 ∉ ({7,17,23,31,47,67,83,331,661}:Finset ℕ)

def gains (previous : ℕ → ℚ) (budget r : ℕ) : Finset ℚ :=
  insert (tail r) ((multipliers budget r).image (fun m => previous (m*r-1)))

theorem gains_nonempty (previous : ℕ→ℚ) (budget r : ℕ) : (gains previous budget r).Nonempty :=
  ⟨tail r,Finset.mem_insert_self ..⟩

def potential (budget : ℕ) : ℕ → ℕ → ℚ
  | 0,r => generic r
  | d+1,r => min (potential budget d r) (if 20000 ≤ r then generic r else
      cost r + (gains (fun i => potential budget d i) budget r).max' (gains_nonempty ..))

theorem potential_succ_le (b d r : ℕ) : potential b (d+1) r ≤ potential b d r := by
  rw [potential]
  exact min_le_left _ _

theorem potential_le_generic (b d r : ℕ) : potential b d r ≤ generic r := by
  induction d with
  | zero => rfl
  | succ d ih => exact (potential_succ_le b d r).trans ih

private theorem tail_positive {r : ℕ} (r3 : 3 < r) : 0 ≤ tail r := by
  have rr : (3:ℚ) < r := by exact_mod_cast r3
  unfold tail
  apply div_nonneg <;> linarith

private theorem cost_le_generic {r : ℕ} (r3 : 3 < r) : cost r ≤ generic r := by
  have rr : (3:ℚ) < r := by exact_mod_cast r3
  unfold cost generic
  apply (div_le_div_iff₀ (by positivity) (by linarith)).mpr
  linarith

theorem cost_le_potential (b d r : ℕ) (r3 : 3 < r) : cost r ≤ potential b d r := by
  induction d with
  | zero => exact cost_le_generic r3
  | succ d ih =>
    rw [potential]
    apply le_min ih
    split
    · exact cost_le_generic r3
    · apply le_add_of_nonneg_right
      exact (tail_positive r3).trans (Finset.le_max' _ _ (Finset.mem_insert_self ..))

private theorem generic_step {r i : ℕ} (r3 : 3 < r) (i3 : 3 < i) (grow : 2*r ≤ i+1) :
    cost r+generic i ≤ generic r := by
  have rr : (3:ℚ) < r := by exact_mod_cast r3
  have ii : (3:ℚ) < i := by exact_mod_cast i3
  have gr : (2:ℚ)*r ≤ i+1 := by exact_mod_cast grow
  have h1 : cost r ≤ 1/((r:ℚ)-1) := by
    unfold cost
    apply (div_le_div_iff₀ (by positivity) (by linarith)).mpr
    linarith
  have h2 : generic i ≤ 1/((r:ℚ)-1) := by
    unfold generic
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  exact (add_le_add h1 h2).trans_eq (by unfold generic; ring)

theorem potential_step {r i b : ℕ} (r3 : 3 < r) (i3 : 3 < i) (grow : 2*r ≤ i+1)
    (edge : 94*r ≤ i+1 ∨ ∃ m ∈ multipliers b r, i=m*r-1) (d : ℕ) :
    cost r+potential b d i ≤ potential b d r := by
  induction d with
  | zero => exact generic_step r3 i3 grow
  | succ d ih =>
    have prev := potential_succ_le b d i
    change cost r+potential b (d+1) i ≤ min (potential b d r) (if 20000 ≤ r then generic r else
      cost r+(gains (fun j => potential b d j) b r).max' (gains_nonempty ..))
    apply le_min ((add_le_add_right prev _).trans ih)
    split
    · exact (add_le_add_right (potential_le_generic b (d+1) i) _).trans (generic_step r3 i3 grow)
    · apply add_le_add_right
      rcases edge with big | ⟨m,allowed,same⟩
      · have rr : (3:ℚ) < r := by exact_mod_cast r3
        have ii : (3:ℚ) < i := by exact_mod_cast i3
        have gr : (94:ℚ)*r ≤ i+1 := by exact_mod_cast big
        have cap : generic i ≤ tail r := by
          unfold generic tail
          apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
          linarith
        exact ((potential_le_generic b (d+1) i).trans cap).trans
          (Finset.le_max' _ _ (Finset.mem_insert_self ..))
      · refine prev.trans (Finset.le_max' _ _ (Finset.mem_insert_of_mem ?_))
        exact Finset.mem_image.mpr ⟨m,allowed,by rw [same]⟩

end Erdos1052Row47Paths

namespace Erdos1052Row47Paths

open Finset

abbrev excluded : Finset ℕ := {7,17,23,31,47,67,83,331,661}

set_option maxRecDepth 12000 in
private theorem even_multiplier_table : ∀ m : Fin 94, 2 ≤ m.val → m.val%2=0 →
    ordCompl[2] m.val ∣ 81 ∨ ∃ t : Fin 47, 3 < t.val ∧ t.val.Prime ∧ t.val ∣ m.val := by
  decide +kernel

theorem admissible_edge {r i b : ℕ} (rp : r.Prime) (ip : i.Prime)
    (r3 : 3 < r) (i3 : 3 < i) (clear : i ∉ excluded) (div : r ∣ i+1)
    (source : ∀ t : ℕ, t.Prime → 3 < t → t ∣ i+1 → 47 ≤ t)
    (budget : i < 20000 → (i+1).factorization 3 ≤ b) :
    2*r ≤ i+1 ∧ (94*r ≤ i+1 ∨ ∃ m ∈ multipliers b r, i=m*r-1) := by
  obtain ⟨m,eq⟩ := div
  have ro := Nat.odd_iff.mp (rp.odd_of_ne_two (by omega))
  have io := Nat.odd_iff.mp (ip.odd_of_ne_two (by omega))
  have even : m%2=0 := by
    have h : (i+1)%2=(r*m)%2 := congrArg (· % 2) eq
    rw [Nat.mul_mod,ro,one_mul,Nat.mod_mod] at h
    omega
  have m2 : 2 ≤ m := by
    have m0 : m ≠ 0 := by intro h; simp [h] at eq
    omega
  have eq' : i+1=m*r := eq.trans (Nat.mul_comm _ _)
  refine ⟨eq' ▸ Nat.mul_le_mul_right r m2,?_⟩
  by_cases hm : 94 ≤ m
  · exact Or.inl (eq' ▸ Nat.mul_le_mul_right r hm)
  right
  have small : m < 94 := by omega
  have odd : ordCompl[2] m ∣ 81 := by
    rcases even_multiplier_table ⟨m,small⟩ m2 even with odd | ⟨t,t3,tp,tm⟩
    · exact odd
    · have big := source t.val tp t3 (tm.trans (show m ∣ i+1 from ⟨r,eq'⟩))
      exact (Nat.not_le_of_lt t.isLt big).elim
  have form : i=m*r-1 := by omega
  refine ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨m2,small⟩,even,odd,?_⟩,form⟩
  rw [←form]
  refine ⟨ip,?_,clear⟩
  by_cases ibig : 20000 ≤ i
  · exact Or.inr ibig
  left
  change ordCompl[2] m ∣ 3^4 at odd
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp odd
  have k3 : (ordCompl[2] m).factorization 3 = k := by
    rw [hk,Nat.factorization_pow_self Nat.prime_three]
  have inc := (Nat.factorization_le_iff_dvd (Nat.ne_of_gt (by omega : 0 < m))
    (Nat.succ_ne_zero i)).mpr (show m ∣ i+1 from ⟨r,eq'⟩) 3
  rw [Nat.factorization_ordCompl,Finsupp.erase_ne (by decide : (3:ℕ) ≠ 2)] at k3
  have kb := inc.trans (budget (by omega))
  rw [hk]
  exact pow_dvd_pow 3 (k3 ▸ kb)

end Erdos1052Row47Paths

namespace Erdos1052Row47Paths

open Finset

def paidCandidates : Finset ℕ := {53,71,107,191,281,383,431,563}

def smallCandidates : Finset ℕ := insert 127 paidCandidates

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem small_terminal_table : ∀ r : Fin 601, 53 ≤ r.val → r.val.Prime →
    r.val ∉ ({7,17,23,31,47,67,83,331,661}:Finset ℕ) → ordCompl[2] (r.val+1) ∣ 34263 →
    r.val ∈ smallCandidates := by decide +kernel

def ternary (L : Finset ℕ) : ℕ := ∑ r ∈ L,(r+1).factorization 3

def other (L : Finset ℕ) : ℕ := ∑ r ∈ L,(r+1).factorization 47

/-- Upper bounds for the depth-three potentials in millionths. -/
def scaled (budget r : ℕ) : ℕ :=
  (match r with
   | 53  => [25656,26002,26002,26002,26002]
   | 71  => [17486,18196,18196,18196,18196]
   | 107 => [9459,11012,11012,11012,11012]
   | 127 => [7981,9180,9235,9235,9235]
   | 191 => [5320,5454,5454,5454,5454]
   | 281 => [4510,4659,4659,4659,4659]
   | 383 => [3911,3911,3911,3911,3911]
   | 431 => [2960,3004,3004,3004,3004]
   | 563 => [2292,2292,2292,2292,2292]
   | _   => []).getD budget 0


def threshold : ℚ := 1-((2:ℚ)^15/34263)*(1+1/(2:ℚ)^40)

def paidSlack (L : Finset ℕ) : ℕ := 4-ternary L + (1-other L)

end Erdos1052Row47Paths

namespace Erdos1052Row47Paths

open Finset

def vettedMultipliers : List ℕ := [2,4,6,8,12,16,18,24,32,36,48,54,64,72]

private theorem even_multipliers_are_vetted :
    ∀ m : Fin 94, 2 ≤ m.val → m.val%2=0 → ordCompl[2] m.val ∣ 81 →
      m.val ∈ vettedMultipliers := by decide +kernel

private def sieveDivisors : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
    101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197]

def passesSieve (v : ℕ) : Prop := if v ≤ 197 then v.Prime else v.gcd sieveDivisors.prod=1

instance (v : ℕ) : Decidable (passesSieve v) := by
  unfold passesSieve
  infer_instance

theorem prime_passes_sieve {v : ℕ} (hp : v.Prime) : passesSieve v := by
  by_cases small : v ≤ 197
  · simpa [passesSieve,small] using hp
  have free : ¬v ∣ sieveDivisors.prod := by
    intro h
    obtain ⟨r,hr,div⟩ := (Prime.dvd_prod_iff hp.prime).mp h
    have props : ∀ r ∈ sieveDivisors, 0 < r ∧ r ≤ 197 := by decide +kernel
    exact small ((Nat.le_of_dvd (props r hr).1 div).trans (props r hr).2)
  simpa [passesSieve,small] using (hp.coprime_iff_not_dvd.mpr free).gcd_eq_one

def viable (b r m : ℕ) : Prop :=
  passesSieve (m*r-1) ∧ ((ordCompl[2] m ∣ 3^b) ∨ 20000 ≤ m*r-1) ∧
    m*r-1 ∉ ({7,17,23,31,47,67,83,331,661}:Finset ℕ)

instance (b r m : ℕ) : Decidable (viable b r m) := by
  unfold viable
  infer_instance

def viableMultipliers (b r : ℕ) : List ℕ := vettedMultipliers.filter (fun m => decide (viable b r m))

theorem viable_of_multiplier {b r m : ℕ} (h : m ∈ multipliers b r) : m ∈ viableMultipliers b r := by
  obtain ⟨range,even,odd,rest⟩ := Finset.mem_filter.mp h
  have bounds := Finset.mem_Ico.mp range
  exact List.mem_filter.mpr
    ⟨even_multipliers_are_vetted ⟨m,bounds.2⟩ bounds.1 even odd,decide_eq_true ⟨prime_passes_sieve rest.1,rest.2⟩⟩


def scale : ℕ := 1000000000

def upperDiv (n d : ℕ) : ℕ := (n+d-1)/d

private theorem upperDiv_scaled (n d : ℕ) (dp : 0 < d) :
    (n:ℚ)/(d:ℚ) ≤ (upperDiv (n*scale) d:ℚ)/(scale:ℚ) := by
  have h := Nat.div_add_mod (n*scale+d-1) d
  have rem := Nat.mod_lt (n*scale+d-1) dp
  have bound : n*scale ≤ d * upperDiv (n*scale) d := by
    unfold upperDiv
    omega
  have dq : (0:ℚ) < d := by exact_mod_cast dp
  have sq : (0:ℚ) < scale := by norm_num [scale]
  have num : (n:ℚ)*scale ≤ (d:ℚ)*upperDiv (n*scale) d := by exact_mod_cast bound
  apply (div_le_div_iff₀ dq sq).mpr
  linarith

private theorem roundGeneric {r : ℕ} (r3 : 3 < r) :
    generic r ≤ (upperDiv (2*scale) (r-1):ℚ)/scale := by
  have h := upperDiv_scaled 2 (r-1) (by omega)
  simpa [generic,Nat.cast_sub (show 1 ≤ r by omega)] using h

private theorem roundTail {r : ℕ} (r3 : 3 < r) :
    tail r ≤ (upperDiv (2*scale) (94*r-2):ℚ)/scale := by
  have h := upperDiv_scaled 2 (94*r-2) (by omega)
  simpa [tail,Nat.cast_sub (show 2 ≤ 94*r by omega)] using h

private theorem roundCost (r : ℕ) :
    cost r ≤ (upperDiv scale (r+1):ℚ)/scale := by
  simpa [cost] using upperDiv_scaled 1 (r+1) (by omega)

def natMax : List ℕ → ℕ → ℕ
  | [], x => x
  | v::xs, x => natMax xs (max v x)

private theorem natMax_initial (xs : List ℕ) (x : ℕ) : x ≤ natMax xs x := by
  induction xs generalizing x with
  | nil => exact le_rfl
  | cons a xs ih => exact (le_max_right _ _).trans (ih _)

private theorem natMax_member {xs : List ℕ} {v : ℕ} (mem : v ∈ xs) (x : ℕ) :
    v ≤ natMax xs x := by
  induction xs generalizing x with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with rfl|rest
    · exact (le_max_left _ _).trans (natMax_initial xs _)
    · exact ih rest _

def integerCap (b : ℕ) : ℕ → ℕ → ℕ
  | 0,r => upperDiv (2*scale) (r-1)
  | d+1,r => if 20000 ≤ r then upperDiv (2*scale) (r-1) else
    upperDiv scale (r+1)+natMax
      ((viableMultipliers b r).map (fun m => integerCap b d (m*r-1)))
      (upperDiv (2*scale) (94*r-2))

private theorem cast_scaled_le {v w : ℕ} (h : v ≤ w) :
    (v:ℚ)/scale ≤ (w:ℚ)/scale := by
  apply div_le_div_of_nonneg_right (by exact_mod_cast h)
  norm_num [scale]

theorem potential_le_integer (b d r : ℕ) (r3 : 3 < r) :
    potential b d r ≤ (integerCap b d r:ℚ)/scale := by
  induction d generalizing r with
  | zero => exact roundGeneric r3
  | succ d ih =>
    change min (potential b d r) (if 20000 ≤ r then generic r else
      cost r+(gains (fun i => potential b d i) b r).max' (gains_nonempty ..)) ≤ _
    apply (min_le_right _ _).trans
    rw [integerCap]
    split_ifs
    · exact roundGeneric r3
    let vals := (viableMultipliers b r).map (fun m => integerCap b d (m*r-1))
    let t := upperDiv (2*scale) (94*r-2)
    have cap : (gains (fun i => potential b d i) b r).max' (gains_nonempty ..) ≤ 
        (natMax vals t:ℚ)/scale := by
      apply Finset.max'_le
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hm
      · exact (roundTail r3).trans (cast_scaled_le (natMax_initial vals t))
      · obtain ⟨m,allowed,rfl⟩ := Finset.mem_image.mp hm
        have m2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp allowed).1).1
        have grow := Nat.mul_le_mul_right r m2
        have vr : 3 < m*r-1 := by omega
        have member : integerCap b d (m*r-1) ∈ vals :=
          List.mem_map.mpr ⟨m,viable_of_multiplier allowed,rfl⟩
        exact (ih _ vr).trans (cast_scaled_le (natMax_member member t))
    exact (add_le_add (roundCost r) cap).trans_eq (by dsimp [vals,t]; push_cast; ring)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem integer_table : ∀ b : Fin 5, ∀ r ∈ smallCandidates,
    integerCap b.val 3 r ≤ 1000*scaled b.val r := by decide +kernel

theorem integer_checked : ∀ b : Fin 5, ∀ r ∈ smallCandidates,
    potential b.val 3 r ≤ (scaled b.val r:ℚ)/1000000 := by
  intro b r hr
  have positive : ∀ r ∈ smallCandidates,3 < r := by decide +kernel
  apply (potential_le_integer _ _ _ (positive r hr)).trans
  calc
    _ ≤ ((1000*scaled b.val r:ℕ):ℚ)/scale := cast_scaled_le (integer_table b r hr)
    _ = _ := by push_cast; norm_num [scale] <;> ring

end Erdos1052Row47Paths

namespace Erdos1052Row47Paths
open Finset

def completeCap (L : Finset ℕ) : ℚ :=
  (∑ r ∈ L,(scaled (4-ternary L) r:ℚ)/1000000)+
    2*(paidSlack L:ℚ)/600+1/1024+1/10000

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem complete_profiles : ∀ L ∈ smallCandidates.powerset, ternary L ≤ 4 → other L ≤ 1 →
    2^15*(∏ r ∈ L,(r+1)) < 34263*(∏ r ∈ L,r) →
    completeCap L < threshold := by decide +kernel

end Erdos1052Row47Paths

/-! The seed and a large prime divisor of the seed reserve two of the
six ternary units in the residual row with numerator 34263. -/

namespace Erdos1052SingletonTerminals
open Finset

theorem reserve_four {R : Finset ℕ} {p : ℕ}
    (pp : p.Prime) (big : 20000 < p) (pm : p%3=2)
    (pr : ∀ r ∈ R, r.Prime ∧ 3 < r)
    (bal : (2^p+1)*(∏ r ∈ R,(r+1))=2^(p-15)*34263*(∏ r ∈ R,r)) :
    ∃ z ∈ R, 20000 < z ∧ (∑ r ∈ R.erase z,(r+1).factorization 3) ≤ 4 := by
  classical
  have dp : 0 < 2^p+1 := by positivity
  have ledger := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1.singleton_ledger (q:=47) (b:=6) dp (by decide : (47:ℕ).Prime) pr bal
  have odd := pp.odd_of_ne_two (by omega)
  obtain ⟨d,ed,dm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_quot_mod (z:=2) odd
  change 1+2^p=3*d at ed
  change d%3=p%3 at dm
  obtain ⟨z,zp,dz,zm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 d (dm.trans pm)
  have zs : z ∣ 2^p+1 := dz.trans ⟨3,by omega⟩
  have zh : z ≠ 2 := by
    rintro rfl
    have even := dvd_pow_self 2 (by omega : p ≠ 0)
    omega
  have z3 : 3 < z := by have := zp.two_le; omega
  have zbig := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1.seed_above pp odd zp z3 zs
  have zR : z ∈ R := by
    by_contra no
    have l := ledger z
    simp only [if_neg zh,if_neg (show z ≠ 3 by omega),if_neg no,if_neg (show z ≠ 47 by omega),
      Nat.add_zero] at l
    have live := zp.factorization_pos_of_dvd dp.ne' zs
    omega
  have no3 : 3 ∉ R := fun h => (Nat.lt_irrefl 3) (pr 3 h).2
  have l := ledger 3
  norm_num [no3] at l
  have seed := Nat.prime_three.factorization_pos_of_dvd dp.ne'
    (show 3 ∣ 2^p+1 from ⟨d,by omega⟩)
  have successor := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero z)
    (show 3 ∣ z+1 by omega)
  change 0 < (z+1).factorization 3 at successor
  have rest := Finset.sum_erase_add (f:=fun r : ℕ => (r+1).factorization 3) R zR
  exact ⟨z,zR,by omega,by omega⟩

end Erdos1052SingletonTerminals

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
  have nn : ∀ q ∈ R, q ≠ 0 := fun q hq => (pr q hq).1.ne_zero
  have ledger := congrArg (fun m : ℕ => m.factorization r) bal
  change (D*(∏q ∈ R,(q+1))).factorization r = (2^k*c*(∏q ∈ R,q)).factorization r at ledger
  rw [Nat.factorization_mul hD.ne' (Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q)),
    Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr nn),
    Nat.factorization_mul (by positivity) hc.ne', Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.add_apply, Nat.factorization_prod_apply (fun q _ => Nat.succ_ne_zero q),
    Nat.factorization_prod_apply nn, Nat.factorization_eq_zero_of_not_dvd rc,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_apply] at ledger
  have sums : (∑ q ∈ R, q.factorization r) = 1 := by
    calc _ = ∑ q ∈ R, (if q=r then 1 else 0) := Finset.sum_congr rfl (fun q hq => by
           rw [(pr q hq).1.factorization]; simp [Finsupp.single_apply])
         _ = _ := by simp [hr]
  simp [show 2 ≠ r by omega,sums] at ledger
  have vi := rp.factorization_pos_of_dvd (Nat.succ_ne_zero i) di
  have vj := rp.factorization_pos_of_dvd (Nat.succ_ne_zero j) dj
  change 0 < (i+1).factorization r at vi
  change 0 < (j+1).factorization r at vj
  have sub : ({i,j}:Finset ℕ) ⊆ R := Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => (q+1).factorization r) sub (by simp)
  rw [Finset.sum_pair ne] at h
  omega

private theorem charge_mono (L K : Finset ℕ) (sub : L ⊆ K) (q : ℕ) :
    (∑ r ∈ L,(r+1).factorization q) ≤ ∑ r ∈ K,(r+1).factorization q :=
  Finset.sum_le_sum_of_subset_of_nonneg sub (by simp)

private theorem largePaidCard {L U : Finset ℕ} (apart : Disjoint L U)
    (pay : ∀ r ∈ U,3 ∣ r+1 ∨ 47 ∣ r+1) (three : ternary (L∪U) ≤ 4) (fortySeven : other (L∪U) ≤ 1) :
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

private theorem largeCap {r d b : ℕ} (floor : d+1 ≤ r) (pos : 0 < d) :
    potential b 3 r ≤ 2/(d:ℚ) := by
  apply (potential_le_generic b 3 r).trans
  have high : (d:ℚ)+1 ≤ r := by exact_mod_cast floor
  have dp : (0:ℚ) < d := by exact_mod_cast pos
  unfold generic
  apply (div_le_div_iff₀ (by linarith) dp).mpr
  linarith

set_option maxHeartbeats 3000000 in
theorem row47_implication
    (potential_table : ∀ b : Fin 5, ∀ r ∈ smallCandidates,
      potential b.val 3 r ≤ (scaled b.val r:ℚ)/1000000)
    (complete_profiles : ∀ L ∈ smallCandidates.powerset, ternary L ≤ 4 → other L ≤ 1 →
      2^15*(∏ r ∈ L,(r+1)) < 34263*(∏ r ∈ L,r) →
      ((∑ r ∈ L,(scaled (4-ternary L) r:ℚ)/1000000)+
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
    simp only [if_neg (show t ≠ 2 by omega),if_neg (show t ≠ 3 by omega),if_neg outside,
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
  have child (i : ℕ) (hi : i ∈ R \ E) : ∃ r ∈ R,r ∣ i+1 := by
    by_contra missing
    obtain ⟨mem,no⟩ := Finset.mem_sdiff.mp hi
    exact no (Finset.mem_filter.mpr ⟨mem,missing⟩)
  let T := E.erase z
  let F := T.filter (fun r => r=127 ∨ 3 ∣ r+1 ∨ 47 ∣ r+1)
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
  have b5 : b < 5 := by dsimp [b]; omega
  have move : (∑ r ∈ R,cost r) ≤ ∑ r ∈ E,potential b 3 r := by
    apply transport R E eSub cost (potential b 3) (potential b 3)
    · intro r hr
      simpa only [ite_self] using cost_le_potential b 3 r (primes r hr).2
    · exact child
    · exact uniq
    · intro r hr i hi di
      have iL : i ∉ L := fun h => leaf (lE h) r hr di
      have smallBudget (ilo : i < 20000) : (i+1).factorization 3 ≤ b := by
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
  have purePays (r : ℕ) (hr : r ∈ P) : ¬3 ∣ r+1 ∧ ¬47 ∣ r+1 := by
    have hm := Finset.mem_sdiff.mp hr
    exact not_or.mp (fun h => hm.2 (Finset.mem_filter.mpr ⟨hm.1,Or.inr h⟩))
  have purePowers (r : ℕ) (hr : r ∈ P) : ∃ e : ℕ, 13 ≤ e ∧ r+1=2^e := by
    have rR := tR (pT hr)
    have rE := pE hr
    have clear := purePays r hr
    have rbig : 201 ≤ r := by
      by_contra! low
      have cases := small r rE (by omega)
      have ne : r ≠ 127 := fun h => (Finset.mem_sdiff.mp hr).2
        (Finset.mem_filter.mpr ⟨pT hr,Or.inl h⟩)
      simp only [smallCandidates,paidCandidates,Finset.mem_insert,Finset.mem_singleton] at cases
      rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first | exact ne rfl | exact clear.1 (by decide) | omega
    apply pure_exponent (pr r rR).1 rbig clear.1
    intro t tp t3 d
    rcases source rR tp t3 d with he|inside
    · exact clear.2 (he ▸ d)
    · exact leaf rE t inside d
  have pureCap : (∑ r ∈ P,potential b 3 r) ≤ 1/1024 := by
    apply le_trans _ (pure_tail P purePowers)
    exact Finset.sum_le_sum (fun r hr => potential_bound (primes r (tR (pT hr))).2)
  have lU : L∪U=F := Finset.union_sdiff_of_subset lF
  have apart : Disjoint L U := Finset.disjoint_sdiff
  have large (r : ℕ) (hr : r ∈ U) : 601 ≤ r := by
    by_contra! low
    exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨uF hr,by omega⟩)
  have counts (r : ℕ) (hr : r ∈ U) : 3 ∣ r+1 ∨ 47 ∣ r+1 :=
    (Finset.mem_filter.mp (uF hr)).2.resolve_left (by have := large r hr; omega)
  have count := largePaidCard apart counts
    (by rw [lU]; exact (charge_mono F (R.erase z) fPast 3).trans budget)
    (by rw [lU]; exact (charge_mono F R fR 47).trans total47)
  have payCap : (∑ r ∈ U,potential b 3 r) ≤ 2*(paidSlack L:ℚ)/600 := by
    calc
      _ ≤ ∑ _ ∈ U,(2/600:ℚ) := by
        apply Finset.sum_le_sum
        intro r hr
        exact largeCap (d:=600) (large r hr) (by decide)
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        have countQ : (U.card:ℚ) ≤ paidSlack L := by exact_mod_cast count
        linarith
  have zCap : (∑ r ∈ E,potential b 3 r) ≤ (∑ r ∈ E.erase z,potential b 3 r)+1/10000 := by
    by_cases he : z ∈ E
    · rw [←Finset.sum_erase_add (f:=potential b 3) E he]
      have cap := largeCap (b:=b) (d:=20000) (r:=z) (by omega) (by decide)
      linarith
    · rw [Finset.erase_eq_of_notMem he]
      linarith
  have lCap : (∑ r ∈ L,potential b 3 r) ≤ ∑ r ∈ L,(scaled b r:ℚ)/1000000 :=
    Finset.sum_le_sum (fun r hr => potential_table ⟨b,b5⟩ r (lCandidates hr))
  have enough := price (p:=p) (v:=15) (c:=34263) (lF.trans fR) (by omega) bal
  have finite := complete_profiles L (Finset.mem_powerset.mpr lCandidates) l3 l47 enough
  have split : (∑ r ∈ E.erase z,potential b 3 r) =
      (∑ r ∈ L,potential b 3 r)+(∑ r ∈ U,potential b 3 r)+(∑ r ∈ P,potential b 3 r) := by
    change (∑ r ∈ T,potential b 3 r) = _
    rw [←Finset.sum_sdiff fT (f:=potential b 3),←Finset.sum_sdiff lF (f:=potential b 3)]
    ring
  have low := loss_lower (v:=15) (c:=34263) (by omega) (by omega) (by decide) bal
  change threshold ≤ ∑ r ∈ R,cost r at low
  change (∑ r ∈ L,(scaled b r:ℚ)/1000000)+2*(paidSlack L:ℚ)/600+1/1024+1/10000 < 
    threshold at finite
  linarith only [move,lCap,pureCap,payCap,zCap,split,low,finite]

end Erdos1052Row47Paths

/-! The full 47-row contradiction, with separately audited arithmetic. -/

namespace Erdos1052Row47Paths

open Finset

theorem no_row47 {R : Finset ℕ} {p : ℕ}
    (pp : p.Prime) (big : 20000 < p) (pm : p%3=2)
    (pr : ∀ r ∈ R,r.Prime ∧ 53 ≤ r ∧ r ∉ excluded)
    (bal : (2^p+1)*(∏r ∈ R,(r+1))=2^(p-15)*34263*(∏r ∈ R,r)) : False :=
  row47_implication integer_checked complete_profiles pp big pm pr bal

end Erdos1052Row47Paths

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1.H3 := by
  refine ⟨20000, ?_⟩
  intro p pp big pm R pr _supplier bal _short
  exact (Erdos1052Row47Paths.no_row47 pp big pm pr bal).elim
