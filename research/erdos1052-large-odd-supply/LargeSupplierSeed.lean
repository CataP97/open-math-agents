import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)

/-! A sufficiently large odd prime-power supply must lead to the 2-component. -/
namespace Erdos1052LargeSupplierSeed

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem cannot_divide_of_shift
    {r k m A B : ℕ} (hk : m + 2 ≤ k ∨ (m = k ∧ 1 < k ∧ k % 4 = 1))
    (hA : Even A) (hOdd : Odd r) (hBA : B < A)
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
  rcases hk with hk | ⟨rfl, hk, hk4⟩
  · omega
  have hProd : A * s = m + 1 := by
    by_contra! hne
    have hLe : m + 2 ≤ A * s := by omega
    have hNext := Nat.mul_le_mul_right (m - 1) hLe
    rw [show m + 2 = (m + 1) + 1 by omega, Nat.add_mul, one_mul] at hNext
    omega
  have hEvenS : Even s := by
    have he : Even (m * m + 1) := (Nat.odd_iff.mpr (by omega : m % 2 = 1)).mul
      (Nat.odd_iff.mpr (by omega : m % 2 = 1)) |>.add_one
    exact (Nat.even_mul.mp (hs ▸ he)).resolve_left (Nat.not_even_iff_odd.mpr hOdd)
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hEvenS
  have hd : 4 ∣ A * s := ⟨a * b, by rw [ha, hb]; ring⟩
  rw [hProd] at hd
  have hm4 := Nat.dvd_iff_mod_eq_zero.mp hd
  omega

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
at a prime from 2^a+1, so 2^a ≥ p^t. The equality case t=e/2 holds
also when p^t>1 and p^t=1 mod 4. -/
theorem large_supply_requires_large_two_component
    {n p t q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hUnique : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = p)
    (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (hqp : q ≠ p)
    (hqD : p ^ t ∣ q + 1)
    (ht : t ≤ n.factorization p)
    (hSize : p ^ (n.factorization p - t) + 2 ≤ p ^ t ∨
      (p ^ (n.factorization p - t) = p ^ t ∧ 1 < p ^ t ∧ p ^ t % 4 = 1)) :
    p ^ t ≤ 2 ^ padicValNat 2 n := by
  classical
  let k := p ^ t
  let a := padicValNat 2 n
  let e := n.factorization p
  let W := n.primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ p ∧
    ∃ A B : ℕ, Even A ∧ 0 < B ∧ B < A ∧ r + B = A * k)
  obtain ⟨hp, hp2, _⟩ := (hUnique p).mpr rfl
  obtain ⟨-, hsimple⟩ := simple_of_unique_repeated h.2.ne' hUnique
  have hk : Odd k := (hp.odd_of_ne_two hp2).pow
  obtain ⟨l, hl⟩ := hqD
  change q + 1 = k * l at hl
  obtain ⟨hlEven, hlo⟩ :=
    even_quotient_and_bound ((Nat.prime_of_mem_primeFactors hq).odd_of_ne_two hq2) hk hl
  have hqW : q ∈ W := by
    refine Finset.mem_filter.mpr ⟨hq, hq2, hqp, l, 1, hlEven, by decide, by omega, ?_⟩
    simpa only [Nat.mul_comm] using hl
  let r := W.max' ⟨q, hqW⟩
  have hrW : r ∈ W := Finset.max'_mem _ _
  obtain ⟨hrm, hr2, hrp, A, B, hA, _, hBA, hshift⟩ := Finset.mem_filter.mp hrW
  have hrPrime := Nat.prime_of_mem_primeFactors hrm
  have hrOdd := hrPrime.odd_of_ne_two hr2
  have hpow : p ^ (e - t) * k = p ^ e := by
    change p ^ (n.factorization p - t) * p ^ t = p ^ n.factorization p
    rw [← pow_add, Nat.sub_add_cancel ht]
  have hrNoCore : ¬ r ∣ 1 + p ^ e := by
    intro heq
    have hw := cannot_divide_of_shift hSize hA hrOdd hBA hshift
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
    have hsW : s ∈ W := Finset.mem_filter.mpr ⟨hsMem, hs2, hsp, A * m, B * m + 1, hA.mul_right _, hu, hv, hw⟩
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

/-- A simple supplier of at least half the multiplicity of p = 1 mod 4
forces the same power of p to fit inside the 2-component. -/
theorem two_component_of_half_supply
    {n p t q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hUnique : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = p)
    (hp4 : p % 4 = 1) (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (hqp : q ≠ p)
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
    exact ⟨rfl, one_lt_pow₀ hp.one_lt htPos.ne', by rw [Nat.pow_mod, hp4, one_pow]; decide⟩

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

/-- For even e, with at most one copy of p from the 2-component and
at most two odd suppliers, one simple supplier carries at least half
the total multiplicity. -/
theorem two_component_of_few_suppliers
    {n p k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hUnique : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = p)
    (hp4 : p % 4 = 1) (he : Even (n.factorization p))
    (hSeed : (2 ^ padicValNat 2 n + 1).factorization p ≤ 1)
    (hk : k ≤ 2)
    (hCount : ((n.primeFactors.erase 2).filter (fun q =>
      0 < (1 + q ^ n.factorization q).factorization p)).card ≤ k) :
    ∃ t : ℕ, n.factorization p ≤ 1 + k * t ∧ n.factorization p ≤ 2 * t ∧
      p ^ t ≤ 2 ^ padicValNat 2 n := by
  obtain ⟨hp, hp2, hpd⟩ := (hUnique p).mpr rfl
  have he2 := (hp.pow_dvd_iff_le_factorization h.2.ne').mp hpd
  let f (q : ℕ) := (1 + q ^ n.factorization q).factorization p
  let S := (n.primeFactors.erase 2).filter fun q => 0 < f q
  have hSumEq : (∑ q ∈ S, f q) = ∑ q ∈ n.primeFactors.erase 2, f q := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hqS
    by_contra! hne
    exact hqS (Finset.mem_filter.mpr ⟨hq, Nat.pos_of_ne_zero hne⟩)
  have hBal := component_balance h hp hp2
  change n.factorization p = (2 ^ padicValNat 2 n + 1).factorization p +
    ∑ q ∈ n.primeFactors.erase 2, f q at hBal
  rw [← hSumEq] at hBal
  have hNonempty : S.Nonempty := by
    by_contra! hs
    simp [hs] at hBal
    omega
  obtain ⟨q, hq, hmax⟩ := S.exists_max_image f hNonempty
  have hUpper : (∑ r ∈ S, f r) ≤ k * f q := by
    have hBound := Finset.sum_le_card_nsmul S f (f q) hmax
    simp only [nsmul_eq_mul] at hBound
    exact hBound.trans (Nat.mul_le_mul_right _ hCount)
  have htHalf : n.factorization p ≤ 2 * f q := by
    have hmul := Nat.mul_le_mul_right (f q) hk
    have heEven := Nat.even_iff.mp he
    omega
  obtain ⟨hq', htPos⟩ := Finset.mem_filter.mp hq
  obtain ⟨hq2, hqM⟩ := Finset.mem_erase.mp hq'
  have hqp : q ≠ p := by
    intro heq
    subst q
    have hpow : p ∣ p ^ n.factorization p := dvd_pow_self _ (by omega)
    have hno : ¬ p ∣ 1 + p ^ n.factorization p := fun hd =>
      hp.not_dvd_one ((Nat.dvd_add_iff_left hpow).mpr hd)
    change 0 < (1 + p ^ n.factorization p).factorization p at htPos
    exact (Nat.ne_of_gt htPos) (Nat.factorization_eq_zero_of_not_dvd hno)
  have htLe : f q ≤ n.factorization p := by
    have hs := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hq
    omega
  obtain ⟨_, hsimple⟩ := simple_of_unique_repeated h.2.ne' hUnique
  have hDiv : p ^ f q ∣ q + 1 := by
    have hd := (hp.pow_dvd_iff_le_factorization
      (by positivity : 1 + q ^ n.factorization q ≠ 0)).mpr (le_refl (f q))
    simpa [hsimple q hqM hq2 hqp, add_comm] using hd
  exact ⟨f q, by omega, htHalf, two_component_of_half_supply h hUnique hp4 hqM hq2 hqp hDiv
    htLe htPos htHalf⟩

/-- In the repeated-257 family, fewer than three odd suppliers force
the 2-component past four times the exponent of 257. A sole odd
supplier improves this past eight times that exponent. -/
theorem single257_few_supplier_threshold
    {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hUnique : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 257)
    (he : 1024 ∣ n.factorization 257) (ha : padicValNat 2 n % 16 = 8)
    (hSeed : (2 ^ padicValNat 2 n + 1).factorization 257 = 1)
    (hCount : ((n.primeFactors.erase 2).filter (fun q =>
      0 < (1 + q ^ n.factorization q).factorization 257)).card ≤ 2) :
    4 * n.factorization 257 + 8 ≤ padicValNat 2 n ∧
    (((n.primeFactors.erase 2).filter (fun q =>
      0 < (1 + q ^ n.factorization q).factorization 257)).card ≤ 1 →
      8 * n.factorization 257 + 8 ≤ padicValNat 2 n) := by
  have hEven : Even (n.factorization 257) :=
    even_iff_two_dvd.mpr ((by decide : 2 ∣ 1024).trans he)
  have htBound (t : ℕ) (ht : 0 < t) (hPow : 257 ^ t ≤ 2 ^ padicValNat 2 n) :
      8 * t < padicValNat 2 n := by
    have hx := Nat.pow_lt_pow_left (by decide : (256 : ℕ) < 257) ht.ne'
    rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul] at hx
    exact (pow_lt_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp (hx.trans_le hPow)
  have he2 := ((by norm_num : Nat.Prime 257).pow_dvd_iff_le_factorization h.2.ne').mp
    ((hUnique 257).mpr rfl).2.2
  obtain ⟨t, -, hHalf, ht⟩ :=
    two_component_of_few_suppliers (k := 2) h hUnique (by decide) hEven hSeed.le le_rfl hCount
  have hA := htBound t (by omega) ht
  refine ⟨by omega, ?_⟩
  intro hOne
  obtain ⟨u, hWhole, hUHalf, hu⟩ :=
    two_component_of_few_suppliers (k := 1) h hUnique (by decide) hEven hSeed.le (by decide) hOne
  have hB := htBound u (by omega) hu
  omega

#print axioms large_supply_requires_large_two_component
#print axioms two_component_of_half_supply
#print axioms two_component_of_few_suppliers
#print axioms single257_few_supplier_threshold

end Erdos1052LargeSupplierSeed
