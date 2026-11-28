import AnySeedAmplification

/-! Additive support bounds for several seed primes in one unitary component. -/

namespace Erdos1052ManySeedSupport

open Finset
open Erdos1052AnySeedAmplification (primitive_prime seed_dvd_next)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

private theorem common_prime_of_coprime_odd_power_sums {x r m l : ℕ}
    (hm : Odd m) (hl : Odd l) (hCross : m.Coprime l)
    (hM : r ∣ x^m + 1) (hL : r ∣ x^l + 1) : r ∣ x + 1 := by
  let y : ZMod r := -(x : ZMod r)
  have hPower {e : ℕ} (he : Odd e) (hDiv : r ∣ x^e + 1) : y^e = 1 := by
    have hz := (ZMod.natCast_eq_zero_iff (x^e + 1) r).mpr hDiv
    push_cast at hz
    have heq : (x : ZMod r)^e = -1 := eq_neg_of_add_eq_zero_left hz
    rw [show y = -(x : ZMod r) by rfl, he.neg_pow, heq, neg_neg]
  have hOrder := Nat.dvd_gcd
    (orderOf_dvd_of_pow_eq_one (hPower hm hM)) (orderOf_dvd_of_pow_eq_one (hPower hl hL))
  rw [hCross.gcd_eq_one] at hOrder
  have hy : y = 1 := by simpa only [pow_one] using orderOf_dvd_iff_pow_eq_one.mp hOrder
  have hx : (x : ZMod r) + 1 = 0 := by
    change -(x : ZMod r) = 1 at hy
    rw [← hy, add_neg_cancel]
  exact (ZMod.natCast_eq_zero_iff (x + 1) r).mp (by simpa only [Nat.cast_add, Nat.cast_one] using hx)

private theorem odd_power_sum_divides {x k m : ℕ} (hk : Odd k) (hm : m ∣ k) :
    x^m + 1 ∣ x^k + 1 := by
  obtain ⟨a, rfl⟩ := hm
  have ha := (Nat.odd_mul.mp hk).2
  simpa only [one_pow, ← pow_mul] using Odd.nat_add_dvd_pow_add_pow (x^m) 1 ha

private theorem noninitial_seed_primes {x p : ℕ}
    (hx3 : x % 3 = 1) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2)
    (hx : p ∣ x + 1) (j : ℕ) :
    ∃ P : Finset ℕ, P.card = j ∧
      ∀ r ∈ P, r.Prime ∧ r ≠ 2 ∧ r % 3 = 2 ∧ r ∣ x^(p^j) + 1 ∧ ¬ r ∣ x + 1 := by
  induction j with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ j ih =>
    obtain ⟨P, hCard, hP⟩ := ih
    obtain ⟨r, hrPrime, hr2, hr3, hrNext, hrPrevious, _⟩ :=
      primitive_prime hx3 hp hp2 hp3 hx j
    have hOdd := hp.odd_of_ne_two hp2
    have hInitial : x + 1 ∣ x^(p^j) + 1 := by
      simpa only [pow_one] using odd_power_sum_divides (x := x)
        (show Odd (p^j) from hOdd.pow) (one_dvd _)
    have hrNot : r ∉ P := fun hr => hrPrevious (hP r hr).2.2.2.1
    refine ⟨insert r P, by rw [card_insert_of_notMem hrNot, hCard], fun q hq => ?_⟩
    rcases mem_insert.mp hq with rfl | hq
    · exact ⟨hrPrime, hr2, hr3, hrNext, fun hr => hrPrevious (hr.trans hInitial)⟩
    · obtain ⟨hqP, hq2, hq3, hqDiv, hqNot⟩ := hP q hq
      exact ⟨hqP, hq2, hq3, hqDiv.trans (seed_dvd_next hOdd j), hqNot⟩

private theorem repeated_in_set_of_component {n q r : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hEven : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 0)
    (hq : q ∈ n.primeFactors) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r % 3 = 2)
    (hDiv : r ∣ 1 + q^n.factorization q) : r ∈ S := by
  have hrDvd := dvd_of_dvd_two_mul (cop2 hr hr2) (dvd_two_mul_of_src h hq hDiv)
  have hrPF := Nat.mem_primeFactors.mpr ⟨hr, hrDvd, h.2.ne'⟩
  have hValPos := fact_pos hrPF
  have hValEven := hEven r hrPF hr3
  exact (hS r).mpr ⟨hr, hr2, (hr.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩

/-- Different initial seed primes of the same component give disjoint
primitive stages. If the component prime is repeated, it uses a
separate place in the repeated-prime set. -/
theorem component_many_seed_support {n q c k : ℕ} {S U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hEven : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 0)
    (hq : q ∈ n.primeFactors) (hk : Odd k) (he : n.factorization q = c * k)
    (hBase : q^c % 3 = 1)
    (hU : ∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ p % 3 = 2 ∧ p ∣ q^c + 1) :
    U.card + (∑ p ∈ U, padicValNat p k) + (if q ∈ S then 1 else 0) ≤ S.card := by
  classical
  let x := q^c
  let j (p : ℕ) := padicValNat p k
  have hLift {m r : ℕ} (hm : m ∣ k) (hr : r ∣ x^m + 1) : r ∣ 1 + q^n.factorization q := by
    have hStep := hr.trans (odd_power_sum_divides hk hm)
    simpa only [x, he, pow_mul, add_comm 1] using hStep
  have hHere {r : ℕ} (hp : r.Prime) (h2 : r ≠ 2) (h3 : r % 3 = 2)
      (hDiv : r ∣ 1 + q^n.factorization q) : r ∈ S :=
    repeated_in_set_of_component h hS hEven hq hp h2 h3 hDiv
  have hSub (p : ℕ) (hp : p ∈ U) : p ∈ S := by
    obtain ⟨hpP, hp2, hp3, hpD⟩ := hU p hp
    exact hHere hpP hp2 hp3 (hLift (one_dvd k) (by simpa only [pow_one, x] using hpD))
  have hSets (p : ℕ) (hp : p ∈ U) : ∃ P : Finset ℕ, P.card = j p ∧
      ∀ r ∈ P, r ∈ S ∧ r ∣ x^(p^(j p)) + 1 ∧ ¬ r ∣ x + 1 ∧ r ∣ 1 + q^n.factorization q := by
    obtain ⟨hpP, hp2, hp3, hpD⟩ := hU p hp
    let : Fact p.Prime := ⟨hpP⟩
    have hkD : p^(j p) ∣ k := (padicValNat_dvd_iff_le hk.pos.ne').mpr le_rfl
    obtain ⟨P, hCard, hP⟩ := noninitial_seed_primes hBase hpP hp2 hp3 hpD (j p)
    refine ⟨P, hCard, fun r hr => ?_⟩
    obtain ⟨hrP, hr2, hr3, hrDiv, hrNot⟩ := hP r hr
    have hrSource := hLift hkD hrDiv
    exact ⟨hHere hrP hr2 hr3 hrSource, hrDiv, hrNot, hrSource⟩
  choose Q hQCard hQ using hSets
  let P (p : ℕ) := if hp : p ∈ U then Q p hp else ∅
  have hP (p : ℕ) (hp : p ∈ U) : (P p).card = j p ∧
      ∀ r ∈ P p, r ∈ S ∧ r ∣ x^(p^(j p)) + 1 ∧ ¬ r ∣ x + 1 ∧ r ∣ 1 + q^n.factorization q := by
    rw [show P p = Q p hp by simp only [P, dif_pos hp]]
    exact ⟨hQCard p hp, hQ p hp⟩
  have hPair : (U : Set ℕ).PairwiseDisjoint P := by
    intro p hp r hr hNe
    apply disjoint_left.mpr
    intro s hsP hsR
    have hpPrime := (hU p hp).1
    have hrPrime := (hU r hr).1
    have hpOdd := hpPrime.odd_of_ne_two (hU p hp).2.1
    have hrOdd := hrPrime.odd_of_ne_two (hU r hr).2.1
    have hCross := Nat.coprime_pow_primes (j p) (j r) hpPrime hrPrime hNe
    obtain ⟨_, hsLeft, hsNot, _⟩ := (hP p hp).2 s hsP
    obtain ⟨_, hsRight, _, _⟩ := (hP r hr).2 s hsR
    exact hsNot (common_prime_of_coprime_odd_power_sums hpOdd.pow hrOdd.pow hCross hsLeft hsRight)
  let V := U.biUnion P
  have hVSub : V ⊆ S := by
    intro r hr
    obtain ⟨p, hp, hrP⟩ := mem_biUnion.mp hr
    exact ((hP p hp).2 r hrP).1
  have hDisjoint : Disjoint U V := by
    apply disjoint_left.mpr
    intro r hrU hrV
    obtain ⟨p, hp, hrP⟩ := mem_biUnion.mp hrV
    exact ((hP p hp).2 r hrP).2.2.1 (hU r hrU).2.2.2
  have hUnion : U ∪ V ⊆ S := union_subset hSub hVSub
  have hCard : (U ∪ V).card = U.card + ∑ p ∈ U, j p := by
    rw [card_union_of_disjoint hDisjoint, show V.card = ∑ p ∈ U, (P p).card from card_biUnion hPair]
    exact congrArg (U.card + ·) (sum_congr rfl (fun p hp => (hP p hp).1))
  have hqNoSource : ¬ q ∣ 1 + q^n.factorization q := by
    intro hDiv
    have hPos := fact_pos hq
    have hPow : q ∣ q^n.factorization q := dvd_pow_self q (by omega)
    exact (Nat.mem_primeFactors.mp hq).1.not_dvd_one ((Nat.dvd_add_left hPow).mp hDiv)
  have hqOutside : q ∉ U ∪ V := by
    intro hMem
    rcases mem_union.mp hMem with hqU | hqV
    · exact hqNoSource (hLift (one_dvd k) (by simpa only [pow_one, x] using (hU q hqU).2.2.2))
    · obtain ⟨p, hp, hqP⟩ := mem_biUnion.mp hqV
      exact hqNoSource ((hP p hp).2 q hqP).2.2.2
  split
  · rename_i hqS
    have hCount := card_le_card (insert_subset_iff.mpr ⟨hqS, hUnion⟩ : insert q (U ∪ V) ⊆ S)
    rwa [card_insert_of_notMem hqOutside, hCard] at hCount
  · rw [add_zero]
    change U.card + ∑ p ∈ U, j p ≤ S.card
    rw [← hCard]
    exact card_le_card hUnion

/-- Each extra copy beyond the initial seed valuation comes from
the odd cofactor of the component exponent. -/
theorem component_lifted_valuation {q c k p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hk : Odd k) (hSeed : p ∣ q^c + 1) :
    padicValNat p (1 + q^(c*k)) = padicValNat p (1 + q^c) + padicValNat p k := by
  let : Fact p.Prime := ⟨hp⟩
  have hNoDvd : ¬ p ∣ q^c := fun hDvd => hp.not_dvd_one ((Nat.dvd_add_right hDvd).mp hSeed)
  simpa only [pow_mul, one_pow, add_comm 1] using
    (padicValNat.pow_add_pow (x := q^c) (y := 1) (hp.odd_of_ne_two hp2) hSeed hNoDvd hk)

#print axioms component_many_seed_support
#print axioms component_lifted_valuation

end Erdos1052ManySeedSupport
