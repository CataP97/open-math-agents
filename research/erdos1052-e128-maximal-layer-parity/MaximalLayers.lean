import LayerOrders
import TernaryParity
import CrossValuation
import PriorReduction

/-! Cardinality saturation and the odd multiplicity of each fresh binary prime. -/

namespace Erdos1052LayerParity

open Finset
open Erdos1052Fermat128 (prime_F two_to_F_valuation)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
  (erdos1052_fresh_layer_general)

def binaryLayer (u i : ℕ) : ℕ := 2 ^ (u*65537^i) + 1

theorem power_F_mod32 (i : ℕ) : 65537 ^ i % 32 = 1 := by
  simpa [Nat.ModEq] using (show 65537 ≡ 1 [MOD 32] by decide).pow i

private theorem exponent_mod32 {u : ℕ} (hu : u%32=16) (i : ℕ) :
    (u*65537^i)%32=16 := by
  rw [Nat.mul_mod, hu, power_F_mod32]

private theorem binaryLayer_mod3 {u : ℕ} (hu : u%32=16) (i : ℕ) :
    binaryLayer u i % 3 = 2 := by
  have hc := exponent_mod32 hu i
  obtain ⟨v, hv⟩ : 2 ∣ u*65537^i := by omega
  unfold binaryLayer
  rw [hv, pow_mul]
  change (4:ℕ)^v + 1 ≡ 2 [MOD 3]
  simpa using ((show 4 ≡ 1 [MOD 3] by decide).pow v).add (Nat.ModEq.refl 1)

private theorem layer_shift (u : ℕ) {i j : ℕ} (hij : i ≤ j) :
    binaryLayer u j = (2 ^ (u*65537^i)) ^ (65537^(j-i)) + 1 := by
  unfold binaryLayer
  rw [← pow_mul, Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hij]

private theorem layer_step (u i : ℕ) :
    binaryLayer u (i+1) = (2 ^ (u*65537^i)) ^ 65537 + 1 := by
  have h := layer_shift u (Nat.le_succ i)
  rw [show i+1-i=1 by omega, pow_one] at h
  exact h

private theorem layer_dvd (u : ℕ) {i j : ℕ} (hij : i ≤ j) :
    binaryLayer u i ∣ binaryLayer u j := by
  rw [layer_shift u hij]
  simpa only [binaryLayer, one_pow] using
    ((by decide : Odd (65537:ℕ)).pow (n:=j-i)).nat_add_dvd_pow_add_pow (2 ^ (u*65537^i)) 1

private theorem layer_nonzero (u i : ℕ) : binaryLayer u i ≠ 0 := Nat.succ_ne_zero _

private theorem layer_prime_odd {u i q : ℕ} (hu : u%32=16) (hq : q.Prime)
    (hd : q ∣ binaryLayer u i) : Odd q := by
  apply hq.odd_of_ne_two
  intro he
  subst q
  have hpow : 0 < u*65537^i := by have := exponent_mod32 hu i; omega
  have hd2 := dvd_pow_self 2 hpow.ne'
  unfold binaryLayer at hd
  have h := Nat.dvd_sub hd hd2
  simp at h

private theorem F_dvd_layer {u : ℕ} (hu : u%32=16) (i : ℕ) :
    65537 ∣ binaryLayer u i := by
  apply Nat.dvd_of_factorization_pos
  unfold binaryLayer
  rw [two_to_F_valuation (exponent_mod32 hu i)]
  omega

theorem saturated_fresh_layers {u k : ℕ} {S : Finset ℕ} (hu : u%32=16)
    (hcap : S.card ≤ k+2) (hQ : 14379237889 ∈ S)
    (hforce : ∀ q : ℕ, q.Prime → q%3=2 → q ∣ binaryLayer u k → q ∈ S) :
    let T := fun i => residueTwoPrimes (binaryLayer u i)
    S.card = k+2 ∧ ((T k).erase 65537).card = k ∧
    (∀ q ∈ (T k).erase 65537, Odd ((binaryLayer u k).factorization q)) ∧
    (∀ i < k, ∃ q ∈ S, q ∈ T (i+1) ∧ q ∉ T i ∧
      T (i+1) = insert q (T i) ∧ 64*65537^(i+1) ∣ q-1) := by
  classical
  dsimp only
  let T (i : ℕ) := residueTwoPrimes (binaryLayer u i)
  have membership {q i : ℕ} : q ∈ T i ↔
      q.Prime ∧ q ∣ binaryLayer u i ∧ q%3=2 := by
    simp [T, residueTwoPrimes, Nat.mem_primeFactors, layer_nonzero, and_assoc]
  have Fmem (i : ℕ) : 65537 ∈ T i := membership.mpr
    ⟨prime_F, F_dvd_layer hu i, by decide⟩
  have mono {i j : ℕ} (hij : i ≤ j) : T i ⊆ T j := by
    intro q hq
    obtain ⟨pr, hd, h3⟩ := membership.mp hq
    exact membership.mpr ⟨pr, hd.trans (layer_dvd u hij), h3⟩
  have hTsub : T k ⊆ S := fun q hq =>
    let ⟨pr,hd,h3⟩ := membership.mp hq
    hforce q pr h3 hd
  have notQ : 14379237889 ∉ T k := by
    intro h
    exact (by decide : 14379237889 % 3 ≠ 2) (membership.mp h).2.2
  have hing := card_le_card (insert_subset hQ hTsub)
  rw [card_insert_of_notMem notQ] at hing
  have hTk : (T k).card ≤ k+1 := by omega
  have fresh (i : ℕ) : ∃ q, q ∈ T (i+1) ∧ q ∉ T i := by
    have hc : 2^(u*65537^i)%3=1 := by
      have h := binaryLayer_mod3 hu i
      unfold binaryLayer at h
      omega
    have hd : 65537 ∣ 2^(u*65537^i)+1 := F_dvd_layer hu i
    obtain ⟨q,pr,_,h3,hn,ho⟩ := erdos1052_fresh_layer_general prime_F
      (by decide) (by decide) hc hd
    refine ⟨q, membership.mpr ⟨pr, by rwa [layer_step], h3⟩, ?_⟩
    exact fun h => ho (membership.mp h).2.1
  have grow (i : ℕ) : (T i).card+1 ≤ (T (i+1)).card := by
    obtain ⟨q, hn, ho⟩ := fresh i
    have hh := card_le_card (insert_subset hn (mono (Nat.le_succ i)))
    rwa [card_insert_of_notMem ho] at hh
  have lower (i : ℕ) : i+1 ≤ (T i).card := by
    induction i with
    | zero => exact card_pos.mpr ⟨65537,Fmem 0⟩
    | succ i ih => have ht := grow i; omega
  have telescope (i d : ℕ) : (T i).card+d ≤ (T (i+d)).card := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hg := grow (i+d)
      exact (Nat.add_le_add_right ih 1).trans hg
  have count (i : ℕ) (hi : i≤k) : (T i).card = i+1 := by
    have hlow := lower i
    have hup := telescope i (k-i)
    rw [show i+(k-i)=k by omega] at hup
    omega
  have hbase : T 0 = {65537} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr (Fmem 0))
      (by rw [count 0 (Nat.zero_le _)]; simp)).symm
  have step_data (i : ℕ) (hi : i<k) : ∃ q ∈ S, q ∈ T (i+1) ∧ q ∉ T i ∧
      T (i+1) = insert q (T i) ∧ 64*65537^(i+1) ∣ q-1 ∧
      Odd ((binaryLayer u k).factorization q) := by
    obtain ⟨q, hn, ho⟩ := fresh i
    have hin : insert q (T i) ⊆ T (i+1) := insert_subset hn (mono (Nat.le_succ i))
    have eq : T (i+1) = insert q (T i) := (eq_of_subset_of_card_le hin (by
      rw [card_insert_of_notMem ho, count i (by omega), count (i+1) (by omega)])).symm
    obtain ⟨hqp, hqdiv, _⟩ := membership.mp hn
    have hqOdd := layer_prime_odd hu hqp hqdiv
    have q2 : q≠2 := fun h => (Nat.not_even_iff_odd.mpr hqOdd) (h.symm ▸ (by decide : Even (2:ℕ)))
    have qF : q≠65537 := fun h => ho (h.symm ▸ Fmem i)
    have qnot : ¬ q ∣ binaryLayer u i := fun h =>
      ho (membership.mpr ⟨hqp,h,(membership.mp hn).2.2⟩)
    have hclass : 64*65537^(i+1) ∣ q-1 :=
      fresh_binary_layer_class hqp q2 prime_F (by decide) (by decide) hu hqdiv qnot
    have hold (p : ℕ) (hp : p∈T i) :
        (binaryLayer u (i+1)).factorization p =
          (binaryLayer u i).factorization p + (if p=65537 then 1 else 0) := by
      obtain ⟨pr, hd, _⟩ := membership.mp hp
      have ho := layer_prime_odd hu pr hd
      rw [layer_step]
      have hf : (65537 : ℕ).factorization p = if p=65537 then 1 else 0 := by
        by_cases he : p=65537
        · subst p
          simp [prime_F.factorization_self]
        · rw [if_neg he]
          exact Nat.factorization_eq_zero_of_not_dvd (fun h =>
            he ((Nat.prime_dvd_prime_iff_eq pr prime_F).mp h))
      rw [← hf]
      exact lift_unit_successor pr ho hd (by decide)
    have hodd := only_fresh_prime_odd (binaryLayer_mod3 hu i) (binaryLayer_mod3 hu (i+1))
      (Fmem i) ho eq hold
    have hvzero : (65537^(k-(i+1)) : ℕ).factorization q = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h =>
        qF ((Nat.prime_dvd_prime_iff_eq hqp prime_F).mp (hqp.dvd_of_dvd_pow h)))
    have hfinal : (binaryLayer u k).factorization q = (binaryLayer u (i+1)).factorization q := by
      rw [layer_shift u (show i+1≤k by omega)]
      rw [lift_unit_successor hqp hqOdd hqdiv ((by decide : Odd (65537:ℕ)).pow), hvzero, add_zero]
      rfl
    exact ⟨q, hTsub (mono (show i+1≤k by omega) hn), hn, ho, eq, hclass, by rwa [hfinal]⟩
  have odd_all (i : ℕ) (hi : i≤k) :
      ∀ q∈T i, q≠65537 → Odd ((binaryLayer u k).factorization q) := by
    induction i with
    | zero =>
      intro q hq hne
      rw [hbase] at hq
      exact (hne (mem_singleton.mp hq)).elim
    | succ i ih =>
      obtain ⟨r, _, _, _, eq, _, hr⟩ := step_data i (by omega)
      intro q hq hne
      rw [eq] at hq
      rcases mem_insert.mp hq with rfl | hq
      · exact hr
      · exact ih (Nat.le_of_succ_le hi) q hq hne
  refine ⟨by have ht := count k le_rfl; omega, ?_, ?_, ?_⟩
  · rw [card_erase_of_mem (Fmem k), count k le_rfl]; omega
  · intro q hq
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    exact odd_all k le_rfl q hq hne
  · intro i hi
    obtain ⟨q, hq, hnew, hof, eq, hc, _⟩ := step_data i hi
    exact ⟨q,hq,hnew,hof,eq,hc⟩

#print axioms power_F_mod32
#print axioms saturated_fresh_layers

end Erdos1052LayerParity
