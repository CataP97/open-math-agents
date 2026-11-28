import FermatKernel
import Erdos1052SeedAmplification
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-! The repeated-prime budget limits what a Fermat seed can supply. -/

namespace Erdos1052FermatKernel

open Finset Erdos1052FermatPrimes
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)

set_option maxRecDepth 4096
set_option maxHeartbeats 500000

open Erdos1052SeedAmplification (seed seed_dvd_next primitive_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
  (prod_one_add_mul_le)

/-- The admissibility and thickness inequalities give a uniform count of
repeated odd primes, using the product comparison in the merged reduction. -/
theorem kernel_card_add_three_lt_of_mass {S : Finset ℕ} {R : ℕ} {lower : ℚ}
    (hR : 5 ≤ R) (hNumerical : 1 + (5/(R : ℚ))*(4/2097) ≤ lower)
    (hDen : ∀ z ∈ S, S.card + 3 ≤ z)
    (hAdmissible : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hThick : lower < ∏ z ∈ S, (1+5/(z : ℚ))) :
    S.card + 3 < R := by
  by_contra! hLarge
  let w (z : ℕ) : ℚ := ((S.card : ℚ) + 3) / ((z : ℚ) - 2 - (S.card : ℚ))
  have hCardQ : (R : ℚ) ≤ (S.card : ℚ)+3 := by exact_mod_cast hLarge
  have hRpos : (0 : ℚ) < (R : ℚ) := by exact_mod_cast (show 0 < R by omega)
  have hScale0 : (0 : ℚ) ≤ 5/(R : ℚ) := div_nonneg (by norm_num) hRpos.le
  have hScale1 : (5 : ℚ)/(R : ℚ) ≤ 1 := (div_le_one hRpos).mpr (by exact_mod_cast hR)
  have hDenPos (z : ℕ) (hz : z ∈ S) : (0 : ℚ) < (z : ℚ)-2-(S.card : ℚ) := by
    have H : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast hDen z hz
    linarith
  have hW (z : ℕ) (hz : z ∈ S) : 0 ≤ w z := div_nonneg (by positivity) (hDenPos z hz).le
  have hId (z : ℕ) (hz : z ∈ S) : 1+w z = ((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ)) := by
    dsimp [w]
    apply (eq_div_iff (hDenPos z hz).ne').mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ (hDenPos z hz).ne']
    ring
  have hpoint (z : ℕ) (hz : z ∈ S) : 1+5/(z : ℚ) ≤ 1+ (5/(R : ℚ))*w z := by
    have hz0 : (0 : ℚ) < (z : ℚ) := by linarith [hDenPos z hz]
    have h1 : (R : ℚ) / (z : ℚ) ≤ w z := by
      dsimp [w]
      calc
        (R : ℚ)/(z : ℚ) ≤ ((S.card : ℚ)+3)/(z : ℚ) :=
          div_le_div_of_nonneg_right (by linarith) hz0.le
        _ ≤ ((S.card : ℚ)+3)/((z : ℚ)-2-(S.card : ℚ)) :=
          div_le_div_of_nonneg_left (by positivity) (hDenPos z hz) (by linarith)
    apply add_le_add_right
    calc
      5/(z : ℚ) = (5/(R : ℚ))*((R : ℚ)/(z : ℚ)) := by
        field_simp
      _ ≤ (5/(R : ℚ))*w z := mul_le_mul_of_nonneg_left h1 hScale0
  have hcompare : (∏ z ∈ S, (1+5/(z : ℚ))) ≤ ∏ z ∈ S, (1+(5/(R : ℚ))*w z) :=
    prod_le_prod (fun _ _ => by positivity) hpoint
  have hscale := prod_one_add_mul_le S w (5/(R : ℚ)) hScale0 hScale1 hW
  have hProduct : ∏ z ∈ S, (1+w z) ≤ 2101/2097 := by
    rwa [prod_congr rfl hId]
  have hGap : (∏ z ∈ S, (1+w z))-1 ≤ 4/2097 := by linarith only [hProduct]
  have hScaled := add_le_add_right (mul_le_mul_of_nonneg_left hGap hScale0) 1
  exact (not_lt_of_ge hNumerical) (hThick.trans_le (hcompare.trans (hscale.trans hScaled)))

/-- The admissibility and thickness inequalities give a uniform count of
repeated odd primes, using the product comparison in the merged reduction. -/
theorem thick_kernel_card_le_twenty {S : Finset ℕ}
    (hDen : ∀ z ∈ S, S.card + 3 ≤ z)
    (hAdmissible : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hThick : 2501 / 2500 < ∏ z ∈ S, (1+5/(z : ℚ))) :
    S.card ≤ 20 := by
  have h := kernel_card_add_three_lt_of_mass (R := 24) (by decide) (by norm_num)
    hDen hAdmissible hThick
  omega

theorem thick_607_kernel_card_le_fortyfour {S : Finset ℕ}
    (hDen : ∀ z ∈ S, S.card + 3 ≤ z)
    (hAdmissible : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hThick : 5001 / 5000 < ∏ z ∈ S, (1+5/(z : ℚ))) :
    S.card ≤ 44 := by
  have h := kernel_card_add_three_lt_of_mass (R := 48) (by decide) (by norm_num)
    hDen hAdmissible hThick
  omega

theorem kernel_has_small_member_of_mass {S : Finset ℕ} {M R : ℕ} {lower : ℚ}
    (hM : 0 < M) (hCard : S.card ≤ R) (hNumerical : (1+5/(M : ℚ))^R ≤ lower)
    (hThick : lower < ∏ z ∈ S, (1+5/(z : ℚ))) : ∃ z ∈ S, z < M := by
  by_contra! hAll
  have hMq : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  have hFactor : ∀ z ∈ S, 1+5/(z : ℚ) ≤ 1+5/(M : ℚ) := by
    intro z hz
    have H : (M : ℚ) ≤ (z : ℚ) := by exact_mod_cast hAll z hz
    apply add_le_add_right
    exact div_le_div_of_nonneg_left (by norm_num) hMq H
  have hBound : (∏ z ∈ S, (1+5/(z : ℚ))) ≤ (1+5/(M : ℚ))^R := by
    calc
      _ ≤ ∏ z ∈ S, (1+5/(M : ℚ)) := prod_le_prod (fun _ _ => by positivity) hFactor
      _ = (1+5/(M : ℚ))^S.card := prod_const _
      _ ≤ _ := by
        have hNonneg : (0 : ℚ) ≤ 5/(M : ℚ) := div_nonneg (by norm_num) hMq.le
        exact pow_le_pow_right₀ (le_add_of_nonneg_right hNonneg) hCard
  exact (not_lt_of_ge (hBound.trans hNumerical)) hThick

private theorem odd_quotient_of_stratum {a b m : ℕ} (hb : 0 < b)
    (ha : a % (2*b) = b) (he : a = b*m) : Odd m := by
  by_contra hOdd
  have hEven := Nat.not_odd_iff_even.mp hOdd
  obtain ⟨k,hk⟩ := even_iff_two_dvd.mp hEven
  have hd : 2*b ∣ a := ⟨k,by rw [he,hk]; ring⟩
  have := Nat.mod_eq_zero_of_dvd hd
  omega

private theorem base_dvd_of_stratum {a b : ℕ} (ha : a % (2*b) = b) : b ∣ a := by
  refine ⟨2*(a/(2*b))+1, ?_⟩
  have h := Nat.div_add_mod a (2*b)
  rw [ha] at h
  calc
    a = (2*b)*(a/(2*b))+b := h.symm
    _ = b*(2*(a/(2*b))+1) := by ring

private theorem seed_stage_dvd_two_seed {a b p j : ℕ}
    (hb : 0 < b) (ha : a % (2*b) = b) (hc : b.Coprime p) (hpj : p^j ∣ a) :
    seed (2^b) p j ∣ 2^a+1 := by
  obtain ⟨m,hm⟩ := (hc.pow_right j).mul_dvd_of_dvd_of_dvd (base_dvd_of_stratum ha) hpj
  have hmOdd := odd_quotient_of_stratum hb ha (show a = b*(p^j*m) by rw [hm,mul_assoc])
  have hmOdd' := (Nat.odd_mul.mp hmOdd).2
  have hdiv := Odd.nat_add_dvd_pow_add_pow (((2 : ℕ)^b) ^ (p^j)) 1 hmOdd'
  simp only [one_pow, ← pow_mul, ← hm] at hdiv
  simpa only [seed,← pow_mul] using hdiv

private theorem seed_mod_of_base_one {b q : ℕ} (hq : 2 < q)
    (hResidue : (2 : ℕ)^b % q = 1) (p j : ℕ) : seed (2^b) p j % q = 2 := by
  unfold seed
  rw [Nat.add_mod, Nat.pow_mod, hResidue, one_pow, Nat.mod_eq_of_lt (by omega : 1 < q),
    Nat.mod_eq_of_lt hq]

private theorem base_residue_three {b : ℕ} (hb : 2 ∣ b) : (2 : ℕ)^b % 3 = 1 := by
  obtain ⟨k,rfl⟩ := hb
  rw [pow_mul, Nat.pow_mod]
  simp

private theorem base_residue_five {b : ℕ} (hb : 4 ∣ b) : (2 : ℕ)^b % 5 = 1 := by
  obtain ⟨k,rfl⟩ := hb
  rw [pow_mul, Nat.pow_mod]
  simp

private theorem repeated_of_seed_residue_two {n q b p j : ℕ} (h : Branch n)
    (hb : 0 < b) (hb4 : 4 ∣ b) (ha : padicValNat 2 n % (2*b) = b)
    (hcop : b.Coprime p) (hp0 : p ≠ 0) (hpd : p^j ∣ padicValNat 2 n)
    (hq : q.Prime) (hq3 : q % 3 = 2) (hqSeed : q ∣ seed (2^b) p j) :
    q ≠ 2 ∧ q^2 ∣ n := by
  have hOdd : Odd (seed (2^b) p j) := by
    unfold seed
    exact (((by decide : Even (2:ℕ)).pow_of_ne_zero hb.ne').pow_of_ne_zero
      (pow_ne_zero _ hp0)).add_one
  have hq2 : q ≠ 2 := fun he =>
    Nat.not_even_iff_odd.mpr hOdd (even_iff_two_dvd.mpr (he ▸ hqSeed))
  have hq5 : q ≠ 5 := fun he => by
    have hzero := Nat.mod_eq_zero_of_dvd (he ▸ hqSeed)
    rw [seed_mod_of_base_one (by decide) (base_residue_five hb4)] at hzero
    omega
  have hqD := hqSeed.trans (seed_stage_dvd_two_seed hb ha hcop hpd)
  have h2m : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h.perfect,h.perfect.2.ne'⟩
  have hd := component_dvd h.perfect h2m
  unfold component at hd
  rw [Nat.factorization_def n Nat.prime_two, Nat.add_comm 1] at hd
  have hqn := (hq.dvd_mul.mp (hqD.trans hd)).resolve_left
    (fun hD => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hD))
  have hqMem := Nat.mem_primeFactors.mpr ⟨hq,hqn,h.perfect.2.ne'⟩
  have hpos := hq.factorization_pos_of_dvd h.perfect.2.ne' hqn
  have hne : n.factorization q ≠ 1 := by
    intro he
    have h3d : 3 ∣ component n q := by
      unfold component
      rw [he,pow_one,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,hq3]
    exact component_avoids_consumed_prime h hqMem (by decide) (by decide) (by decide)
      (s := 5) (by decide) (by decide) h.five (by decide) hq5 (by decide) h3d
  exact ⟨hq2,(hq.pow_dvd_iff_le_factorization h.perfect.2.ne').mpr (by omega)⟩

private theorem noninitial_seed_primes {x p : ℕ} (hx : Even x) (hx3 : x % 3 = 1)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2) (hpx : p ∣ x+1) (j : ℕ) :
    ∃ P : Finset ℕ, P.card = j ∧
      ∀ q ∈ P, q.Prime ∧ q % 3 = 2 ∧ q ∣ seed x p j ∧ ¬q ∣ x+1 ∧ p < q := by
  induction j with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ j ih =>
    obtain ⟨P,hCard,hP⟩ := ih
    have hNested : ∀ k, x+1 ∣ seed x p k := by
      intro k
      induction k with
      | zero => simp [seed]
      | succ k ih' => exact ih'.trans (seed_dvd_next (hp.odd_of_ne_two hp2) k)
    obtain ⟨q,hq,hq3,hqNew,hqOld,hOrder⟩ := primitive_prime hx hx3 hp hp2 hp3 hpx j
    have hqNot : q ∉ P := fun hqMem => hqOld (hP q hqMem).2.2.1
    have hOrderSize := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hOrder
    have hBaseSize : p ≤ p^(j+1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (show 1 ≤ j+1 by omega)
    have hPq : p < q := by omega
    refine ⟨insert q P,by rw [card_insert_of_notMem hqNot,hCard],?_⟩
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · exact ⟨hq,hq3,hqNew,fun hd => hqOld (hd.trans (hNested j)),hPq⟩
    · obtain ⟨hrp,hr3,hrD,hrNot,hrBig⟩ := hP r hr
      exact ⟨hrp,hr3,hrD.trans (seed_dvd_next (hp.odd_of_ne_two hp2) j),hrNot,hrBig⟩

private theorem noninitial_kernel_members {n p b : ℕ} {S : Finset ℕ}
    (h : Branch n) (hb : 0 < b) (hb4 : 4 ∣ b) (ha : padicValNat 2 n % (2*b) = b)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2) (hBase : p ∣ 2^b+1)
    (hc : b.Coprime p) :
    ∃ P : Finset ℕ, P.card = padicValNat p (padicValNat 2 n) ∧ P ⊆ S ∧
      ∀ q ∈ P, q ∣ seed (2^b) p (padicValNat p (padicValNat 2 n)) ∧
        ¬q ∣ (2 : ℕ)^b+1 ∧ p < q := by
  let : Fact p.Prime := ⟨hp⟩
  let j := padicValNat p (padicValNat 2 n)
  have hx := (by decide : Even (2:ℕ)).pow_of_ne_zero hb.ne'
  have hx3 := base_residue_three ((by decide : 2 ∣ 4).trans hb4)
  obtain ⟨P,hCard,hP⟩ := noninitial_seed_primes hx hx3 hp hp2 hp3 hBase j
  have hPS : P ⊆ S := by
    intro q hq
    obtain ⟨hqP,hq3,hqSeed,_⟩ := hP q hq
    obtain ⟨hq2,hqSq⟩ := repeated_of_seed_residue_two h hb hb4 ha hc hp.ne_zero pow_padicValNat_dvd hqP hq3 hqSeed
    exact (hS q).mpr ⟨hqP,hq2,hqSq⟩
  exact ⟨P,hCard,hPS,fun q hq => (hP q hq).2.2⟩

/-- Every additional p-adic digit of the exponent of two forces a new
repeated odd prime outside the primes of the initial Fermat factor. -/
theorem seed_repetition_consumes_kernel_slots {n p b : ℕ} {S U : Finset ℕ}
    (h : Branch n) (hb : 0 < b) (hb4 : 4 ∣ b) (ha : padicValNat 2 n % (2*b) = b)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2) (hBase : p ∣ 2^b+1)
    (hc : b.Coprime p) (hU : U ⊆ S) (hBaseU : ∀ q ∈ U, q ∣ 2^b+1) :
    padicValNat p (padicValNat 2 n) + U.card ≤ S.card := by
  obtain ⟨P,hCard,hPS,hP⟩ := noninitial_kernel_members h hb hb4 ha hS hp hp2 hp3 hBase hc
  have hDisjoint : Disjoint P U := disjoint_left.mpr fun q hq hu =>
    (hP q hq).2.1 (hBaseU q hu)
  have hh := card_le_card (union_subset hPS hU)
  rw [card_union_of_disjoint hDisjoint,hCard] at hh
  exact hh

/-- A repeated prime smaller than all tracked primes consumes one more slot. -/
theorem seed_slots_with_smaller_member {n p b M : ℕ} {S U : Finset ℕ}
    (h : Branch n) (hb : 0 < b) (hb4 : 4 ∣ b) (ha : padicValNat 2 n % (2*b) = b)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2) (hBase : p ∣ 2^b+1)
    (hc : b.Coprime p) (hU : U ⊆ S) (hBaseU : ∀ q ∈ U, q ∣ 2^b+1)
    (hM : M ≤ p) (hUM : ∀ q ∈ U, M ≤ q) (hSmall : ∃ z ∈ S, z < M) :
    padicValNat p (padicValNat 2 n) + U.card + 1 ≤ S.card := by
  obtain ⟨P,hCard,hPS,hP⟩ := noninitial_kernel_members h hb hb4 ha hS hp hp2 hp3 hBase hc
  have hDisjoint : Disjoint P U := disjoint_left.mpr fun q hq hu =>
    (hP q hq).2.1 (hBaseU q hu)
  obtain ⟨z,hz,hzSmall⟩ := hSmall
  have hzP : z ∉ P := fun hpz => (not_lt_of_ge (hM.trans (hP z hpz).2.2.le)) hzSmall
  have hzU : z ∉ U := fun huz => (not_lt_of_ge (hUM z huz)) hzSmall
  have hzUnion : z ∉ P ∪ U := by simp [hzP,hzU]
  have hCount := card_le_card (insert_subset_iff.mpr ⟨hz,union_subset hPS hU⟩)
  rwa [card_insert_of_notMem hzUnion,card_union_of_disjoint hDisjoint,hCard] at hCount

private theorem only_initial_prime_of_coprime_stages {x q m l : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hml : m.Coprime l)
    (hm : q ∣ x^m+1) (hl : q ∣ x^l+1) : q ∣ x+1 := by
  let : Fact q.Prime := ⟨hq⟩
  let y : ZMod q := x
  have hTwo : (2 : ZMod q) ≠ 0 := fun h =>
    hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa only [Nat.cast_ofNat] using h)))
  have hPower {e : ℕ} (h : q ∣ x^e+1) : y^e = -1 := by
    have h' := (ZMod.natCast_eq_zero_iff (x^e+1) q).mpr h
    push_cast at h'
    exact eq_neg_of_add_eq_zero_left h'
  have hOrder {e : ℕ} (h : q ∣ x^e+1) : orderOf y ∣ 2*e := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm,pow_mul,hPower h,neg_pow,one_pow]
    norm_num
  have hGcd := Nat.dvd_gcd (hOrder hm) (hOrder hl)
  rw [Nat.gcd_mul_left,hml.gcd_eq_one,mul_one] at hGcd
  have hSq : y^2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hGcd
  have hProd : (y-1)*(y+1) = 0 := by linear_combination hSq
  rcases mul_eq_zero.mp hProd with hOne | hMinus
  · have hy : y = 1 := sub_eq_zero.mp hOne
    have hNeg : (1 : ZMod q) = -1 := by simpa [hy] using hPower hm
    exact (hTwo (by linear_combination hNeg)).elim
  · apply (ZMod.natCast_eq_zero_iff (x+1) q).mp
    simpa [y] using hMinus

/-- The higher stages of distinct seed primes use disjoint new members
of the repeated-prime set. The smaller member is outside them all. -/
theorem seed_slots_sum_with_smaller_member {n b M : ℕ} {S U : Finset ℕ}
    (h : Branch n) (hb : 0 < b) (hb4 : 4 ∣ b) (ha : padicValNat 2 n % (2*b) = b)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hU : U ⊆ S)
    (hInfo : ∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ p % 3 = 2 ∧ p ∣ 2^b+1 ∧ b.Coprime p)
    (hMin : ∀ q ∈ U, M ≤ q) (hSmall : ∃ z ∈ S, z < M) :
    (∑ p ∈ U, padicValNat p (padicValNat 2 n)) + U.card + 1 ≤ S.card := by
  classical
  let v (p : ℕ) := padicValNat p (padicValNat 2 n)
  have hex (p) (hp : p ∈ U) : ∃ P : Finset ℕ, P.card = v p ∧ P ⊆ S ∧
      ∀ q ∈ P, q ∣ seed (2^b) p (v p) ∧ ¬q ∣ (2 : ℕ)^b+1 ∧ p < q := by
    obtain ⟨hpP,hp2,hp3,hpB,hpC⟩ := hInfo p hp
    exact noninitial_kernel_members h hb hb4 ha hS hpP hp2 hp3 hpB hpC
  choose Q hQcard hQsub hQ using hex
  let P (p : ℕ) := if hp : p ∈ U then Q p hp else ∅
  have hP (p) (hp : p ∈ U) : (P p).card = v p ∧ P p ⊆ S ∧
      ∀ q ∈ P p, q ∣ seed (2^b) p (v p) ∧ ¬q ∣ (2 : ℕ)^b+1 ∧ p < q := by
    simpa only [P,dif_pos hp] using And.intro (hQcard p hp) (And.intro (hQsub p hp) (hQ p hp))
  have hPair : (U : Set ℕ).PairwiseDisjoint P := by
    intro p hp r hr hne
    apply disjoint_left.mpr
    intro q hqp hqr
    have hqS := (hS q).mp ((hP p hp).2.1 hqp)
    have hc : (p^v p).Coprime (r^v r) :=
      Nat.coprime_pow_primes _ _ (hInfo p hp).1 (hInfo r hr).1 hne
    exact ((hP p hp).2.2 q hqp).2.1 (only_initial_prime_of_coprime_stages
      hqS.1 hqS.2.1 hc ((hP p hp).2.2 q hqp).1 ((hP r hr).2.2 q hqr).1)
  let V := U.biUnion P
  have hVS : V ⊆ S := by
    intro q hq
    obtain ⟨p,hp,hqp⟩ := mem_biUnion.mp hq
    exact (hP p hp).2.1 hqp
  have hVU : Disjoint V U := disjoint_left.mpr fun q hq hqu => by
    obtain ⟨p,hp,hqp⟩ := mem_biUnion.mp hq
    exact ((hP p hp).2.2 q hqp).2.1 ((hInfo q hqu).2.2.2.1)
  obtain ⟨z,hz,hzMin⟩ := hSmall
  have hzV : z ∉ V := by
    intro hzV
    obtain ⟨p,hp,hzp⟩ := mem_biUnion.mp hzV
    have h : p < z := ((hP p hp).2.2 z hzp).2.2
    exact (not_lt_of_ge (hMin p hp)) (lt_trans h hzMin)
  have hzU : z ∉ U := fun hzU => (not_lt_of_ge (hMin z hzU)) hzMin
  have hC := card_le_card (insert_subset_iff.mpr ⟨hz,union_subset hVS hU⟩ :
    insert z (V ∪ U) ⊆ S)
  rw [card_insert_of_notMem (by simp [hzV,hzU]),card_union_of_disjoint hVU] at hC
  have hEval : V.card = ∑ p ∈ U, v p := by
    rw [card_biUnion hPair]
    exact sum_congr rfl (fun p hp => (hP p hp).1)
  rwa [hEval] at hC

private theorem valuation_of_two_seed {a b p : ℕ}
    (hb : 0 < b) (ha : a % (2*b) = b) (hp : p.Prime) (hp2 : p ≠ 2)
    (hBase : p ∣ 2^b+1) (hc : b.Coprime p) :
    padicValNat p (2^a+1) = padicValNat p (2^b+1) + padicValNat p a := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨m,hm⟩ := base_dvd_of_stratum ha
  have hmOdd := odd_quotient_of_stratum hb ha hm
  have hNoP : ¬ p ∣ (2:ℕ)^b := fun hd =>
    hp.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr hBase)
  have hNoPb : ¬ p ∣ b := (hp.coprime_iff_not_dvd.mp hc.symm)
  have hlte := padicValNat.pow_add_pow (x := (2:ℕ)^b) (y := 1)
    (hp.odd_of_ne_two hp2) hBase hNoP hmOdd
  rw [hm,pow_mul,padicValNat.mul hb.ne' (Odd.pos hmOdd).ne',
    padicValNat.eq_zero_of_not_dvd hNoPb,zero_add]
  simpa only [one_pow] using hlte

/-- Exact supply balance for an odd prime which divides the initial seed. -/
theorem fermat_seed_supply_balance {n b p : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hb : 0 < b)
    (ha : padicValNat 2 n % (2*b) = b) (hp : p.Prime) (hp2 : p ≠ 2)
    (hBase : p ∣ 2^b+1) (hc : b.Coprime p) :
    n.factorization p = padicValNat p (2^b+1) + padicValNat p (padicValNat 2 n) +
      ∑ q ∈ n.primeFactors.erase 2, (component n q).factorization p := by
  have h2m : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have h2p : (2 : ℕ).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))
  calc
    n.factorization p = (2*n).factorization p := by
      rw [Nat.factorization_mul (by decide) h.2.ne',Finsupp.coe_add,Pi.add_apply,h2p,zero_add]
    _ = _ := by
      rw [← prod_eq_two_mul h, Nat.factorization_prod (fun _ _ => by positivity),
        Finsupp.finsetSum_apply, ← Finset.add_sum_erase _ _ h2m]
      unfold component
      rw [Nat.factorization_def n Nat.prime_two,add_comm 1,
        Nat.factorization_def _ hp,valuation_of_two_seed hb ha hp hp2 hBase hc]

theorem initial_seed_valuation_one {p b : ℕ} (hp : p.Prime)
    (h1 : p ∣ 2^b+1) (h2 : ¬p^2 ∣ 2^b+1) : padicValNat p (2^b+1) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hnz : (2 : ℕ)^b+1 ≠ 0 := by positivity
  have hLower := (padicValNat_dvd_iff_le hnz).mp (by simpa only [pow_one] using h1 :
    p ^ 1 ∣ 2^b+1)
  have hUpper := (not_congr (padicValNat_dvd_iff_le (p := p) (n := 2) hnz)).mp h2
  omega

/-- A seed occurring once in the Fermat number cannot supply more copies
than its one initial copy and the remaining kernel slots. -/
theorem odd_supply_from_kernel_capacity {n p b e : ℕ} {S U : Finset ℕ}
    (h : Branch n) (hb : 0 < b) (hb4 : 4 ∣ b) (ha : padicValNat 2 n % (2*b) = b)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2) (hBase : p ∣ 2^b+1)
    (hBaseSq : ¬p^2 ∣ 2^b+1) (hc : b.Coprime p)
    (hU : U ⊆ S) (hBaseU : ∀ q ∈ U, q ∣ 2^b+1) (hDemand : p^e ∣ n) :
    e + U.card ≤ S.card + 1 +
      ∑ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q).factorization p := by
  have hSlots := seed_repetition_consumes_kernel_slots h hb hb4 ha hS hp hp2 hp3 hBase hc hU hBaseU
  have hBal := fermat_seed_supply_balance h.perfect hb ha hp hp2 hBase hc
  rw [initial_seed_valuation_one hp hBase hBaseSq] at hBal
  have hDemand' := (hp.pow_dvd_iff_le_factorization h.perfect.2.ne').mp hDemand
  unfold component at hBal
  omega

theorem kernel_mem_of_forced_power {n p e : ℕ} {S : Finset ℕ}
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (he : 2 ≤ e) (hd : p^e ∣ n) :
    p ∈ S :=
  (hS p).mpr ⟨hp,hp2,(Nat.pow_dvd_pow p he).trans hd⟩

#print axioms thick_kernel_card_le_twenty
#print axioms thick_607_kernel_card_le_fortyfour
#print axioms kernel_has_small_member_of_mass
#print axioms seed_slots_with_smaller_member
#print axioms seed_slots_sum_with_smaller_member
#print axioms seed_repetition_consumes_kernel_slots
#print axioms fermat_seed_supply_balance
#print axioms odd_supply_from_kernel_capacity

end Erdos1052FermatKernel
