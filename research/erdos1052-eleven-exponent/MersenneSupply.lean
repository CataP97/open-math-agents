import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Large odd supplies and a power-of-two exception

With a sole repeated odd prime, the half-supply boundary is controlled
by the case of remainder gap one along simple-prime supply chains.
-/
namespace Erdos1052MersenneSupply

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem cannot_divide_of_shift
    {r k m A B : ℕ} (hk : m + 2 ≤ k ∨ (m = k ∧ 1 < k ∧ ¬ ∃ j : ℕ, k + 1 = 2 ^ j))
    (hkOdd : Odd k) (hOdd : Odd r) (hBA : B < A)
    (hTight : B + 1 = A → ∃ j : ℕ, A = 2 ^ j)
    (hr : r + B = A * k) : ¬ r ∣ m * k + 1 := by
  rintro ⟨s, hs⟩
  have hs0 : 0 < s := by
    by_contra! h0
    have : s = 0 := by omega
    simp [this] at hs
  have hv : B * s < A * s := Nat.mul_lt_mul_of_pos_right hBA hs0
  have hEq : m * k + 1 + B * s = (A * s) * k := by
    calc
      _ = (r + B) * s := by rw [Nat.add_mul, hs]
      _ = _ := by rw [hr]; ring
  have hu : m < A * s := by
    by_contra! he
    have hl := Nat.mul_le_mul_right k he
    omega
  have hId : (A * s) * k = (A * s) * (k - 1) + A * s := by
    have hh : (k - 1).succ = k := by omega
    rw [← Nat.mul_succ, hh]
  have hBound : (A * s) * (k - 1) ≤ m * k := by omega
  have hLower := Nat.mul_le_mul_right (k - 1) (Nat.succ_le_of_lt hu)
  change (m + 1) * (k - 1) ≤ (A * s) * (k - 1) at hLower
  have hms : m * (k - 1) + m = m * k := by
    have hh : (k - 1).succ = k := by omega
    rw [← Nat.mul_succ, hh]
  have hid : (m + 1) * (k - 1) + m = m * k + (k - 1) := by
    rw [Nat.add_mul, one_mul, add_right_comm, hms]
  rcases hk with hk | ⟨rfl, hk, hkNoPow⟩
  · omega
  have hm3 : 3 ≤ m := by
    have hOdd := Nat.odd_iff.mp hkOdd
    omega
  have hProd : A * s = m + 1 := by
    by_contra! hne
    have hLe : m + 2 ≤ A * s := by omega
    have hNext := Nat.mul_le_mul_right (m - 1) hLe
    rw [show m + 2 = (m + 1) + 1 by omega, Nat.add_mul, one_mul] at hNext
    omega
  have hEvenS : Even s := by
    have he : Even (m * m + 1) := (hkOdd.mul hkOdd).add_one
    exact (Nat.even_mul.mp (hs ▸ he)).resolve_left (Nat.not_even_iff_odd.mpr hOdd)
  have hSmall : B * s + 1 = m := by
    rw [hProd, Nat.add_mul, one_mul] at hEq
    omega
  have hsLe : s ≤ 2 := by
    have hle := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hBA)
    rw [Nat.succ_mul, hProd] at hle
    omega
  have hs2 : s = 2 := by
    have hEven := Nat.even_iff.mp hEvenS
    omega
  have hGap : B + 1 = A := by
    rw [hs2] at hProd hSmall
    omega
  obtain ⟨j, hj⟩ := hTight hGap
  exact hkNoPow ⟨j + 1, by rw [pow_succ, ← hj, ← hs2, hProd]⟩

private theorem tight_after_shift {A B l : ℕ} (hBA : B < A) (hl : 2 ≤ l)
    (hOld : B + 1 = A → ∃ j : ℕ, A = 2 ^ j)
    (hNew : (B * l + 1) + 1 = A * l) : ∃ j : ℕ, A * l = 2 ^ j := by
  have hLe := Nat.mul_le_mul_right l (Nat.succ_le_of_lt hBA)
  rw [Nat.succ_mul] at hLe
  have hl2 : l = 2 := by omega
  have hGap : B + 1 = A := by
    rw [hl2] at hNew
    omega
  obtain ⟨j, hj⟩ := hOld hGap
  exact ⟨j + 1, by rw [hj, hl2, pow_succ]⟩

private theorem shift_of_source
    {r s k A B l : ℕ} (hBA : B < A) (hr : r + B = A * k)
    (hs : s + 1 = r * l) (hl : 2 ≤ l) :
    0 < B * l + 1 ∧ B * l + 1 < A * l ∧ s + (B * l + 1) = (A * l) * k := by
  have hlevel := Nat.mul_le_mul_right l (Nat.succ_le_of_lt hBA)
  rw [Nat.succ_mul] at hlevel
  refine ⟨by omega, by omega, ?_⟩
  calc
    s + (B * l + 1) = (s + 1) + B * l := by omega
    _ = (r + B) * l := by rw [hs, Nat.add_mul]
    _ = _ := by rw [hr]; ring

private theorem even_quotient_and_bound
    {u k l : ℕ} (hu : Odd u) (hk : Odd k) (heq : u + 1 = k * l) :
    Even l ∧ 2 ≤ l := by
  have he := Nat.even_mul.mp (heq ▸ hu.add_one)
  have hEven := he.resolve_left (Nat.not_even_iff_odd.mpr hk)
  have hPos : 0 < l := by
    by_contra! hz
    have hz' : l = 0 := by omega
    simp [hz'] at heq
  exact ⟨hEven, by have hh := Nat.even_iff.mp hEven; omega⟩

/-- Suppose the sole repeated odd prime is p, and a simple component
supplies p^t. If p^t > p^(e-t)+1, its simple supply chain must end
at a prime from 2^a+1, so 2^a ≥ p^t. The equality case t=e/2 also
holds when p^t>1 and p^t+1 is not a power of two. -/
theorem large_supply_requires_large_two_component
    {n p t q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hUnique : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = p)
    (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (hqp : q ≠ p)
    (hqD : p ^ t ∣ q + 1)
    (ht : t ≤ n.factorization p)
    (hSize : p ^ (n.factorization p - t) + 2 ≤ p ^ t ∨
      (p ^ (n.factorization p - t) = p ^ t ∧ 1 < p ^ t ∧ ¬ ∃ j : ℕ, p ^ t + 1 = 2 ^ j)) :
    p ^ t ≤ 2 ^ padicValNat 2 n := by
  classical
  let k := p ^ t
  let a := padicValNat 2 n
  let e := n.factorization p
  let W := n.primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ p ∧
    ∃ A B : ℕ, 0 < B ∧ B < A ∧ r + B = A * k ∧ (B + 1 = A → ∃ j : ℕ, A = 2 ^ j))
  obtain ⟨hp, hp2, _⟩ := (hUnique p).mpr rfl
  obtain ⟨-, hsimple⟩ := simple_of_unique_repeated h.2.ne' hUnique
  have hk : Odd k := (hp.odd_of_ne_two hp2).pow
  obtain ⟨l, hl⟩ := hqD
  change q + 1 = k * l at hl
  obtain ⟨_, hlo⟩ :=
    even_quotient_and_bound ((Nat.prime_of_mem_primeFactors hq).odd_of_ne_two hq2) hk hl
  have hqW : q ∈ W := by
    refine Finset.mem_filter.mpr ⟨hq, hq2, hqp, l, 1, by decide, by omega, ?_, ?_⟩
    · simpa only [Nat.mul_comm] using hl
    · intro h
      exact ⟨1, by omega⟩
  let r := W.max' ⟨q, hqW⟩
  have hrW : r ∈ W := Finset.max'_mem _ _
  obtain ⟨hrm, hr2, hrp, A, B, _, hBA, hshift, hTight⟩ := Finset.mem_filter.mp hrW
  have hrPrime := Nat.prime_of_mem_primeFactors hrm
  have hrOdd := hrPrime.odd_of_ne_two hr2
  have hpow : p ^ (e - t) * k = p ^ e := by
    change p ^ (n.factorization p - t) * p ^ t = p ^ n.factorization p
    rw [← pow_add, Nat.sub_add_cancel ht]
  have hrNoCore : ¬ r ∣ 1 + p ^ e := by
    intro heq
    have hw := cannot_divide_of_shift hSize hk hrOdd hBA hTight hshift
    rw [hpow, Nat.add_comm] at hw
    exact hw heq
  have htop : r ∣ 2 ^ a + 1 := by
    by_contra! hnot
    have hRd : r ∣ 2 * n := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hrm) 2
    rw [← prod_eq_two_mul h] at hRd
    obtain ⟨s, hsMem, hsD⟩ := (Prime.dvd_finsetProd_iff hrPrime.prime _).mp hRd
    have hs2 : s ≠ 2 := by
      intro heq
      subst s
      rw [Nat.factorization_def n Nat.prime_two, Nat.add_comm] at hsD
      exact hnot hsD
    have hsp : s ≠ p := by
      intro heq
      subst s
      change r ∣ 1 + p ^ e at hsD
      exact hrNoCore hsD
    have hsExp := hsimple s hsMem hs2 hsp
    rw [hsExp, pow_one, Nat.add_comm] at hsD
    obtain ⟨m, hm⟩ := hsD
    obtain ⟨_, hmo⟩ :=
      even_quotient_and_bound ((Nat.prime_of_mem_primeFactors hsMem).odd_of_ne_two hs2) hrOdd hm
    obtain ⟨hu, hv, hw⟩ := shift_of_source hBA hshift hm hmo
    have hsW : s ∈ W := Finset.mem_filter.mpr ⟨hsMem, hs2, hsp, A * m, B * m + 1, hu, hv, hw,
      tight_after_shift hBA hmo hTight⟩
    have hLe : s ≤ r := Finset.le_max' _ _ hsW
    have hrBig := hrPrime.two_le
    have hDouble := Nat.mul_le_mul_left r hmo
    omega
  have hqLe : q ≤ r := Finset.le_max' _ _ hqW
  have hrLe := Nat.le_of_dvd (Nat.succ_pos _) htop
  have hkLower : 2 * k ≤ q + 1 := by
    rw [hl, Nat.mul_comm 2]
    exact Nat.mul_le_mul_left k hlo
  have hkBig : 2 ≤ k := by omega
  change k ≤ (2 : ℕ) ^ a
  omega

private theorem odd_power_add_one_mod_double {p t : ℕ}
    (hp : Odd p) (hp1 : 1 < p) (ht : Odd t) :
    p ^ t + 1 ≡ p + 1 [MOD 2 * (p + 1)] := by
  have hP : 0 < p ^ 2 := pow_pos (by omega) 2
  have hOdd := Nat.odd_iff.mp hp
  have hEven : Even (p-1) := Nat.even_iff.mpr (by omega)
  obtain ⟨u, hu⟩ := even_iff_two_dvd.mp hEven
  have hDiv : 2 * (p+1) ∣ p^2 - 1 := by
    refine ⟨u, ?_⟩
    rw [show p^2 - 1 = (p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1,
      hu, ← Nat.mul_assoc, Nat.mul_comm (p+1) 2]
  have hSquare : p^2 ≡ 1 [MOD 2*(p+1)] :=
    (Nat.modEq_of_dvd' (by omega : 1 ≤ p^2) hDiv).symm
  obtain ⟨v, hv⟩ := ht
  rw [hv, pow_succ, pow_mul]
  simpa only [one_pow, one_mul] using ((hSquare.pow v).mul_right p).add_right 1

/-- An odd base greater than one has no proper positive power whose
successor is a power of two. -/
theorem power_add_one_eq_power_of_two_imp {p t j : ℕ} (hp : Odd p) (hp1 : 1 < p)
    (ht : 0 < t) (hj : p ^ t + 1 = 2 ^ j) : t = 1 := by
  by_contra! ht1
  have htLarge : 1 < t := by omega
  by_cases htOdd : Odd t
  · have hd : p + 1 ∣ p ^ t + 1 := by
      simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow p 1 htOdd
    rw [hj] at hd
    obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hPow := pow_lt_pow_right₀ hp1 htLarge
    rw [pow_one] at hPow
    have huLt : u < j := (pow_lt_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp (by
      rw [← hu, ← hj]
      omega)
    have hD : 2 * (p+1) ∣ p^t + 1 := by
      rw [hj, hu, ← pow_succ']
      exact pow_dvd_pow 2 (Nat.succ_le_of_lt huLt)
    have hMod := odd_power_add_one_mod_double hp hp1 htOdd
    have hImpossible : 2 * (p+1) ∣ p+1 :=
      Nat.modEq_zero_iff_dvd.mp (hMod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hD))
    have hLe := Nat.le_of_dvd (Nat.succ_pos _) hImpossible
    omega
  · have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
      have hh := Nat.odd_iff.mp hp
      omega
    have hSq : p ^ 2 % 4 = 1 := by
      rw [Nat.pow_mod]
      rcases hp4 with h | h <;> rw [h]
    obtain ⟨u, hu⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp htOdd)
    have hT : p ^ t % 4 = 1 := by
      rw [hu, pow_mul, Nat.pow_mod, hSq, one_pow]
      decide
    have hBig : 1 < p ^ t := one_lt_pow₀ hp1 ht.ne'
    have hj2 : 2 ≤ j := by
      by_contra! hSmall
      interval_cases j <;> norm_num at hj <;> omega
    have hd : 4 ∣ p ^ t + 1 := hj.symm ▸ (pow_dvd_pow 2 hj2)
    have hMod := Nat.dvd_iff_mod_eq_zero.mp hd
    rw [Nat.add_mod, hT] at hMod
    norm_num at hMod

/-- A simple supplier of at least half the multiplicity of a prime p with p+1 not a power of two
forces the same power of p to fit inside the 2-component. -/
theorem two_component_of_half_supply
    {n p t q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hUnique : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = p)
    (hNo : t ≠ 1 ∨ ¬ ∃ j : ℕ, p + 1 = 2 ^ j) (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (hqp : q ≠ p)
    (hqD : p ^ t ∣ q + 1) (ht : t ≤ n.factorization p) (htPos : 0 < t)
    (hHalf : n.factorization p ≤ 2 * t) :
    p ^ t ≤ 2 ^ padicValNat 2 n := by
  apply large_supply_requires_large_two_component h hUnique hq hq2 hqp hqD ht
  have hp := ((hUnique p).mpr rfl).1
  rcases lt_or_eq_of_le hHalf with hlt | heq
  · left
    have hPow := pow_lt_pow_right₀ hp.one_lt (show n.factorization p - t < t by omega)
    have hpo := hp.odd_of_ne_two ((hUnique p).mpr rfl).2.1
    have hP1 := Nat.odd_iff.mp (Odd.pow (n := n.factorization p - t) hpo)
    have hP2 := Nat.odd_iff.mp (Odd.pow (n := t) hpo)
    omega
  · right
    have hEq : n.factorization p - t = t := by omega
    rw [hEq]
    have hpo := hp.odd_of_ne_two ((hUnique p).mpr rfl).2.1
    refine ⟨rfl, one_lt_pow₀ hp.one_lt htPos.ne', ?_⟩
    rintro ⟨j, hj⟩
    have hOne := power_add_one_eq_power_of_two_imp hpo hp.one_lt htPos hj
    rcases hNo with h | h
    · exact h hOne
    · exact h ⟨j, by simpa [hOne] using hj⟩

private theorem component_balance
    {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime) (hp2 : p ≠ 2) :
    n.factorization p =
      (2 ^ padicValNat 2 n + 1).factorization p +
        ∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization p := by
  have h2m := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, h.2.ne'⟩
  have h2p : (2 : ℕ).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))
  calc
    n.factorization p = (2 * n).factorization p := by
      rw [Nat.factorization_mul (by decide) h.2.ne', Finsupp.coe_add, Pi.add_apply, h2p, zero_add]
    _ = _ := by
      rw [← prod_eq_two_mul h, Nat.factorization_prod (fun _ _ => by positivity),
        Finsupp.finsetSum_apply, ← Finset.add_sum_erase _ _ h2m,
        Nat.factorization_def n Nat.prime_two, add_comm 1 (2 ^ padicValNat 2 n)]

/-- If at most two odd components together supply all but one copy
of the repeated prime, some supplier carries at least half its exponent. -/
theorem two_component_of_near_full_supply
    {n p k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hUnique : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = p)
    (hNo : ¬ ∃ j : ℕ, p + 1 = 2 ^ j) (he : Even (n.factorization p))
    (S : Finset ℕ) (hSub : S ⊆ n.primeFactors.erase 2) (hk : k ≤ 2) (hCount : S.card ≤ k)
    (hCover : n.factorization p ≤ 1 +
      ∑ q ∈ S, (1 + q ^ n.factorization q).factorization p) :
    ∃ t : ℕ, n.factorization p ≤ 1 + k * t ∧ n.factorization p ≤ 2 * t ∧
      p ^ t ≤ 2 ^ padicValNat 2 n := by
  obtain ⟨hp, hp2, hpd⟩ := (hUnique p).mpr rfl
  have he2 := (hp.pow_dvd_iff_le_factorization h.2.ne').mp hpd
  let f (q : ℕ) := (1 + q ^ n.factorization q).factorization p
  change n.factorization p ≤ 1 + ∑ q ∈ S, f q at hCover
  have hNonempty : S.Nonempty := by
    by_contra! hs
    simp [hs] at hCover
    omega
  obtain ⟨q, hq, hmax⟩ := S.exists_max_image f hNonempty
  have hUpper : (∑ r ∈ S, f r) ≤ k * f q := by
    have hBound := Finset.sum_le_card_nsmul S f (f q) hmax
    simp only [nsmul_eq_mul] at hBound
    exact hBound.trans (Nat.mul_le_mul_right _ hCount)
  have hCum : n.factorization p ≤ 1 + k * f q := by omega
  have htHalf : n.factorization p ≤ 2 * f q := by
    have hmul := Nat.mul_le_mul_right (f q) hk
    have heEven := Nat.even_iff.mp he
    omega
  have hPos : 0 < f q := by omega
  obtain ⟨hq2, hqM⟩ := Finset.mem_erase.mp (hSub hq)
  have hqp : q ≠ p := by
    intro heq
    subst q
    have hpow : p ∣ p ^ n.factorization p := dvd_pow_self _ (by omega)
    have hno : ¬ p ∣ 1 + p ^ n.factorization p := fun hd =>
      hp.not_dvd_one ((Nat.dvd_add_iff_left hpow).mpr hd)
    change 0 < (1 + p ^ n.factorization p).factorization p at hPos
    exact (Nat.ne_of_gt hPos) (Nat.factorization_eq_zero_of_not_dvd hno)
  have hBal := component_balance h hp hp2
  change n.factorization p = (2 ^ padicValNat 2 n + 1).factorization p +
    ∑ q ∈ n.primeFactors.erase 2, f q at hBal
  have htLe : f q ≤ n.factorization p := by
    have hs := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (hSub hq)
    omega
  obtain ⟨_, hsimple⟩ := simple_of_unique_repeated h.2.ne' hUnique
  have hDiv : p ^ f q ∣ q + 1 := by
    have hd := (hp.pow_dvd_iff_le_factorization
      (by positivity : 1 + q ^ n.factorization q ≠ 0)).mpr (le_refl (f q))
    simpa [hsimple q hqM hq2 hqp, add_comm] using hd
  exact ⟨f q, hCum, htHalf, two_component_of_half_supply h hUnique (Or.inr hNo) hqM hq2 hqp hDiv
    htLe hPos htHalf⟩

/-- A prime equal to three modulo four cannot be supplied by an even
power of two plus one. -/
theorem no_even_seed_supply {p a : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) (ha : Even a) :
    ¬ p ∣ 2 ^ a + 1 := by
  intro hdiv
  let : Fact p.Prime := ⟨hp⟩
  have h0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdiv
  push_cast at h0
  obtain ⟨k, rfl⟩ := ha
  have hEq : (2 : ZMod p) ^ (k + k) = -1 := eq_neg_of_add_eq_zero_left h0
  have hs : IsSquare (-1 : ZMod p) := ⟨2 ^ k, by rw [← hEq, pow_add]⟩
  exact (FiniteField.isSquare_neg_one_iff.mp hs) (by rw [ZMod.card, hp4])

private theorem eleven_not_mersenne : ¬ ∃ j : ℕ, (11 : ℕ) + 1 = 2 ^ j := by
  rintro ⟨j, hj⟩
  have hd : 3 ∣ (11 : ℕ) + 1 := by decide
  rw [hj] at hd
  exact (by decide : ¬ 3 ∣ (2 : ℕ)) (Nat.prime_three.dvd_of_dvd_pow hd)

private theorem eleven_exponent_comparison {a t : ℕ} (hPos : 0 < t) (hPow : 11 ^ t ≤ 2 ^ a) :
    83 * t < 24 * a := by
  have hLower : 2 ^ (83 * t) < 11 ^ (24 * t) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left (by decide : (2 : ℕ)^83 < 11^24) hPos.ne'
  have hUpper : 11 ^ (24 * t) ≤ 2 ^ (24 * a) := by
    rw [Nat.mul_comm 24 t, Nat.mul_comm 24 a, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left hPow 24
  exact (pow_lt_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp (hLower.trans_le hUpper)

/-- With the known supplier 43, at most two other odd suppliers force
one of them to carry at least half the exponent of 11. -/
theorem eleven_weight_bound {n k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hUnique : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 11)
    (he : Even (n.factorization 11)) (ha : Even (padicValNat 2 n))
    (h43 : 43 ∣ n) (hk : k ≤ 2)
    (hCount : ((n.primeFactors.erase 2).filter (fun q =>
      0 < (1 + q ^ n.factorization q).factorization 11)).card ≤ k + 1) :
    ∃ t, n.factorization 11 ≤ 1 + k * t ∧ 83 * t < 24 * padicValNat 2 n := by
  let f (q : ℕ) := (1 + q ^ n.factorization q).factorization 11
  let S := (n.primeFactors.erase 2).filter (fun q => 0 < f q)
  let T := S.erase 43
  have hp : Nat.Prime 11 := by norm_num
  have h43P : Nat.Prime 43 := by norm_num
  have h43Mem : 43 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h43P, h43, h.2.ne'⟩
  obtain ⟨_, hsimple⟩ := simple_of_unique_repeated h.2.ne' hUnique
  have h43V : f 43 = 1 := by
    change (1 + 43 ^ n.factorization 43).factorization 11 = 1
    rw [hsimple _ h43Mem (by decide) (by decide), pow_one]
    change (44 : ℕ).factorization 11 = 1
    have h1 := hp.factorization_pos_of_dvd (by decide : (44 : ℕ) ≠ 0) (by decide : 11 ∣ (44 : ℕ))
    have h2 : (44 : ℕ).factorization 11 < 2 := by
      by_contra! ht
      exact (by decide : ¬ 11 ^ 2 ∣ (44 : ℕ)) ((hp.pow_dvd_iff_le_factorization (by decide)).mpr ht)
    omega
  have h43In : 43 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, h43Mem⟩, by omega⟩
  have hSeed : (2 ^ padicValNat 2 n + 1).factorization 11 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    exact no_even_seed_supply hp (by decide) ha
  have hBal := component_balance h hp (by decide)
  change n.factorization 11 = (2 ^ padicValNat 2 n + 1).factorization 11 +
    ∑ q ∈ n.primeFactors.erase 2, f q at hBal
  have hSum : (∑ q ∈ S, f q) = ∑ q ∈ n.primeFactors.erase 2, f q := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hqS
    by_contra! hn
    exact hqS (Finset.mem_filter.mpr ⟨hq, Nat.pos_of_ne_zero hn⟩)
  rw [hSeed, zero_add, ← hSum, ← Finset.add_sum_erase _ _ h43In, h43V] at hBal
  change n.factorization 11 = 1 + ∑ q ∈ T, f q at hBal
  have hTs : T ⊆ n.primeFactors.erase 2 :=
    (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
  have hTC : T.card + 1 = S.card := Finset.card_erase_add_one h43In
  have hC : S.card ≤ k + 1 := hCount
  obtain ⟨t, hES, ht, hPow⟩ :=
    two_component_of_near_full_supply h hUnique eleven_not_mersenne he T hTs hk
      (by omega) hBal.le
  have he2 := (hp.pow_dvd_iff_le_factorization h.2.ne').mp ((hUnique 11).mpr rfl).2.2
  exact ⟨t, hES, eleven_exponent_comparison (by omega) hPow⟩

/-- With 43 present and e≥194, at most three odd suppliers imply a≥338,
and at most two imply a≥674 in the a=2 mod 4 branch. -/
theorem eleven_threshold_from_few_suppliers {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hUnique : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 11)
    (he194 : 194 ≤ n.factorization 11) (he : Even (n.factorization 11))
    (ha4 : padicValNat 2 n % 4 = 2) (ha20 : padicValNat 2 n % 20 ≠ 10) (h43 : 43 ∣ n) :
    let S := (n.primeFactors.erase 2).filter (fun q => 0 < (1 + q ^ n.factorization q).factorization 11)
    (S.card ≤ 3 → 338 ≤ padicValNat 2 n) ∧ (S.card ≤ 2 → 674 ≤ padicValNat 2 n) := by
  dsimp only
  have ha : Even (padicValNat 2 n) := Nat.even_iff.mpr (by omega)
  constructor
  · intro hc
    obtain ⟨t, hES, hA⟩ := eleven_weight_bound h hUnique he ha h43 le_rfl hc
    omega
  · intro hc
    obtain ⟨t, hES, hA⟩ := eleven_weight_bound (k := 1) h hUnique he ha h43 (by decide) hc
    omega

set_option maxRecDepth 4096 in
/-- The exceptional boundary really occurs at the known unitary perfect
number 90. The simple component 5 supplies one of the two copies of 3. -/
theorem boundary_example_90 :
    Erdos1052.IsUnitaryPerfect 90 ∧
    (∀ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ 90 ↔ r = 3) ∧
    (90 : ℕ).factorization 3 = 2 ∧ 5 ∈ (90 : ℕ).primeFactors ∧
    3 ∣ (5 : ℕ) + 1 ∧ 2 ^ padicValNat 2 90 < 3 := by
  have hThree (k : ℕ) : (3 : ℕ)^k ∣ 90 ↔ k ≤ (90 : ℕ).factorization 3 :=
    Nat.prime_three.pow_dvd_iff_le_factorization (by decide)
  have h3Lo : 2 ≤ (90 : ℕ).factorization 3 := (hThree 2).mp (by decide)
  have h3Hi : (90 : ℕ).factorization 3 < 3 := by
    by_contra! h
    exact (by decide : ¬ (3 : ℕ)^3 ∣ 90) ((hThree 3).mpr h)
  have hTwo (k : ℕ) : (2 : ℕ)^k ∣ 90 ↔ k ≤ (90 : ℕ).factorization 2 :=
    Nat.prime_two.pow_dvd_iff_le_factorization (by decide)
  have h2Lo : 1 ≤ (90 : ℕ).factorization 2 := (hTwo 1).mp (by decide)
  have h2Hi : (90 : ℕ).factorization 2 < 2 := by
    by_contra! h
    exact (by decide : ¬ (2 : ℕ)^2 ∣ 90) ((hTwo 2).mpr h)
  have h2Val : padicValNat 2 90 = 1 := by
    rw [← Nat.factorization_def _ Nat.prime_two]
    omega
  refine ⟨Erdos1052.isUnitaryPerfect_90, ?_, by omega,
    Nat.mem_primeFactors.mpr ⟨Nat.prime_five, by decide, by decide⟩, by decide, ?_⟩
  swap
  · rw [h2Val]
    decide
  have hf : ∀ r : Fin 10, r.val.Prime ∧ r.val ≠ 2 ∧ r.val ^ 2 ∣ 90 ↔ r.val = 3 := by decide
  intro r
  constructor
  · rintro ⟨hp, hp2, hd⟩
    have hSize := Nat.le_of_dvd (by decide : 0 < 90) hd
    have hr : r < 10 := by
      by_contra! hLarge
      have h := Nat.pow_le_pow_left hLarge 2
      norm_num at h
      omega
    exact (hf ⟨r, hr⟩).mp ⟨hp, hp2, hd⟩
  · rintro rfl
    decide

#print axioms power_add_one_eq_power_of_two_imp
#print axioms large_supply_requires_large_two_component
#print axioms two_component_of_half_supply
#print axioms two_component_of_near_full_supply
#print axioms no_even_seed_supply
#print axioms eleven_weight_bound
#print axioms eleven_threshold_from_few_suppliers
#print axioms boundary_example_90

end Erdos1052MersenneSupply
