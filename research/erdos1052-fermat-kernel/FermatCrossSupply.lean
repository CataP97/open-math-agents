import Erdos1052Pocklington
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.Multiplicity

/-! Bounds on valuation supplied by a single odd component. -/

namespace Erdos1052FermatCrossSupply

private theorem even_predecessor {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 2 ∣ p-1 := by
  obtain ⟨j,hj⟩ := hp.odd_of_ne_two hp2
  exact ⟨j,by omega⟩

/-- The valuation supplied by an odd component is controlled by the
prime's valuation in the base Fermat congruence and in the exponent. -/
theorem component_valuation_le {p q e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : 1 < q) (hqp : ¬ p ∣ q) (he : 0 < e) :
    (1+q^e).factorization p ≤ (q^(p-1)-1).factorization p + padicValNat p e := by
  let : Fact p.Prime := ⟨hp⟩
  have hx : 1 < q^(p-1) := one_lt_pow₀ hq (by have := hp.two_le; omega)
  have hxpos : 1 < (q^(p-1))^e := one_lt_pow₀ hx he.ne'
  have hNz : (q^(p-1))^e - 1 ≠ 0 := (Nat.sub_pos_of_lt hxpos).ne'
  have hqUnit : (q : ZMod p) ≠ 0 := fun hz =>
    hqp ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  have hFermat := ZMod.pow_card_sub_one_eq_one hqUnit
  have hDbase : p ∣ q^(p-1)-1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [Nat.cast_sub hx.le,Nat.cast_pow,Nat.cast_one,hFermat,sub_self])
  have hOdd := hp.odd_of_ne_two hp2
  have hNoP : ¬ p ∣ q^(p-1) := fun hd => hqp (hp.dvd_of_dvd_pow hd)
  have hV := padicValNat.pow_sub_pow (p := p) (x := q^(p-1)) (y := 1)
    hOdd hx hDbase hNoP he.ne'
  rw [one_pow] at hV
  have h1 : 1+q^e ∣ (q^e)^2-1 := by
    have heq : (q^e)^2-1 = (q^e+1)*(q^e-1) := by
      simpa only [one_pow] using Nat.pow_two_sub_pow_two (q^e) 1
    rw [heq, Nat.add_comm 1]
    exact dvd_mul_right _ _
  have h2 : (q^e)^2-1 ∣ (q^e)^(p-1)-1 :=
    Nat.pow_sub_one_dvd_pow_sub_one (x := q^e) (even_predecessor hp hp2)
  have hd : 1+q^e ∣ (q^(p-1))^e-1 := by
    simpa only [← pow_mul, mul_comm e (p-1)] using h1.trans h2
  rw [Nat.factorization_def _ hp,Nat.factorization_def _ hp,← hV]
  exact (padicValNat_dvd_iff_le hNz).mp (pow_padicValNat_dvd.trans hd)

theorem base_valuation_le_one {p q : ℕ} (hp : p.Prime) (hq : 1 < q)
    (hCalc : (q : ZMod (p^2))^(p-1) ≠ 1) :
    (q^(p-1)-1).factorization p ≤ 1 := by
  have hPow : 1 < q^(p-1) := one_lt_pow₀ hq (by have := hp.two_le; omega)
  by_contra! hToo
  have hd := (hp.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt hPow).ne').mpr
    (show 2 ≤ (q^(p-1)-1).factorization p by omega)
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_sub hPow.le,Nat.cast_pow,Nat.cast_one] at he
  exact hCalc (sub_eq_zero.mp he)

theorem mul_padicValNat_le {p e C : ℕ} (hp : p.Prime) (hpC : C ≤ p) (he : 0 < e) :
    C * padicValNat p e ≤ e := by
  let : Fact p.Prime := ⟨hp⟩
  have hBound : ∀ j : ℕ, C*j ≤ p^j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      by_cases h0 : j=0
      · simpa [h0] using hpC
      have hpow : p ≤ p^j := le_self_pow₀ hp.one_lt.le h0
      calc
        C*(j+1) = C*j+C := by ring
        _ ≤ p^j + p^j := Nat.add_le_add ih (hpC.trans hpow)
        _ = p^j*2 := by ring
        _ ≤ p^j*p := Nat.mul_le_mul_left _ hp.two_le
  exact (hBound _).trans (Nat.le_of_dvd he pow_padicValNat_dvd)

theorem four_mul_padicValNat_le {p e : ℕ} (hp : p.Prime) (hp4 : 4 ≤ p) (he : 0 < e) :
    4 * padicValNat p e ≤ e :=
  mul_padicValNat_le hp hp4 he

#print axioms component_valuation_le
#print axioms base_valuation_le_one
#print axioms four_mul_padicValNat_le


open Finset

/-- With at most three tracked primes, a sufficiently large exponent
forces a quantitative supply from outside the tracked set. -/
private theorem outside_supply_inequality {n B C W : ℕ} {U : Finset ℕ}
    (hn : 0 < n) (hU : U ⊆ n.primeFactors.erase 2) (hCard : U.card ≤ 3)
    (hC : 3 ≤ C) (hW : 0 < W) (hPrime : ∀ p ∈ U, p.Prime ∧ C ≤ p)
    (hBalance : ∀ p ∈ U, n.factorization p ≤ B +
      ∑ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q).factorization p)
    (hCross : ∀ p ∈ U, ∀ q ∈ U, q ≠ p → (q^(p-1)-1).factorization p ≤ 1)
    (hLarge : ∃ p ∈ U, W ≤ n.factorization p) :
    ∃ p ∈ U, W ≤ n.factorization p ∧ C*n.factorization p ≤
      C*(B+2+(∑ q ∈ (n.primeFactors.erase 2) \ U, (1+q^n.factorization q).factorization p))
      +2*n.factorization p := by
  obtain ⟨w,hw,hLargeW⟩ := hLarge
  let f (q : ℕ) := n.factorization q
  let hNE : U.Nonempty := ⟨w,hw⟩
  obtain ⟨p,hp,hMax⟩ := exists_mem_eq_sup' hNE f
  have hMaximum (q : ℕ) (hq : q ∈ U) : f q ≤ f p := by
    rw [← hMax]
    exact le_sup' f hq
  have hLargeP := hLargeW.trans (hMaximum w hw)
  obtain ⟨hpPrime,hpC⟩ := hPrime p hp
  have hp2 : p ≠ 2 := by omega
  let g (q : ℕ) := (1+q^f q).factorization p
  refine ⟨p,hp,hLargeP,?_⟩
  have hSelf : g p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have hPos : 0 < f p := hW.trans_le hLargeP
    have hd : p ∣ p^f p := dvd_pow_self _ hPos.ne'
    exact fun he => hpPrime.not_dvd_one ((Nat.dvd_add_iff_left hd).mpr he)
  have hInside : (∑ q ∈ U.erase p, g q) = ∑ q ∈ U, g q := by
    have h := add_sum_erase U g hp
    rwa [hSelf,zero_add] at h
  have hSplit := sum_sdiff (f := g) hU
  rw [← hInside] at hSplit
  have hBound (q : ℕ) (hq : q ∈ U.erase p) : C*g q ≤ C+f p := by
    obtain ⟨hqp,hqU⟩ := mem_erase.mp hq
    have hqPrime := (hPrime q hqU).1
    have hqD := Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (hU hqU))
    have hExponent : 0 < f q := hqPrime.factorization_pos_of_dvd hn.ne' hqD
    have hnp : ¬p ∣ q := fun he => hqp ((Nat.prime_dvd_prime_iff_eq hpPrime hqPrime).mp he).symm
    have hg := component_valuation_le hpPrime hp2 hqPrime.one_lt hnp hExponent
    have hc := hCross p hp q hqU hqp
    have hVal := mul_padicValNat_le hpPrime hpC hExponent
    have hqMax := hMaximum q hqU
    change g q ≤ (q^(p-1)-1).factorization p + padicValNat p (f q) at hg
    calc
      C*g q ≤ C*(1+padicValNat p (f q)) := Nat.mul_le_mul_left C (hg.trans (Nat.add_le_add_right hc _))
      _ = C+C*padicValNat p (f q) := by rw [Nat.mul_add,mul_one]
      _ ≤ C+f p := Nat.add_le_add_left (hVal.trans hqMax) C
  have hSmall : (U.erase p).card ≤ 2 := by rw [card_erase_of_mem hp]; omega
  have hSum : C*(∑ q ∈ U.erase p, g q) ≤ 2*(C+f p) := by
    rw [mul_sum]
    calc
      ∑ q ∈ U.erase p, C*g q ≤ ∑ _q ∈ U.erase p, (C+f p) :=
        sum_le_sum hBound
      _ = (U.erase p).card * (C+f p) := by simp
      _ ≤ 2*(C+f p) := Nat.mul_le_mul_right _ hSmall
  have hTotal := hBalance p hp
  change f p ≤ B + ∑ q ∈ n.primeFactors.erase 2, g q at hTotal
  rw [← hSplit] at hTotal
  calc
    C*f p ≤ C*(B+(∑ q ∈ (n.primeFactors.erase 2) \ U, g q))+C*(∑ q ∈ U.erase p, g q) := by
      simpa only [← Nat.add_assoc, ← Nat.mul_add] using Nat.mul_le_mul_left C hTotal
    _ ≤ C*(B+(∑ q ∈ (n.primeFactors.erase 2) \ U, g q))+2*(C+f p) :=
      Nat.add_le_add_left hSum _
    _ = C*(B+2+(∑ q ∈ (n.primeFactors.erase 2) \ U, g q))+2*f p := by ring

/-- With at most three tracked primes, a sufficiently large exponent
forces a quantitative supply from outside the tracked set. -/
theorem outside_supply_of_large_demand {n B M : ℕ} {U : Finset ℕ}
    (hn : 0 < n) (hU : U ⊆ n.primeFactors.erase 2) (hCard : U.card ≤ 3)
    (hPrime : ∀ p ∈ U, p.Prime ∧ 4 ≤ p)
    (hBalance : ∀ p ∈ U, n.factorization p ≤ B +
      ∑ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q).factorization p)
    (hCross : ∀ p ∈ U, ∀ q ∈ U, q ≠ p → (q^(p-1)-1).factorization p ≤ 1)
    (hLarge : ∃ p ∈ U, 2*B+4+2*M ≤ n.factorization p) :
    ∃ p ∈ U, 2*B+4+2*M ≤ n.factorization p ∧
      M ≤ ∑ q ∈ (n.primeFactors.erase 2) \ U, (1+q^n.factorization q).factorization p := by
  obtain ⟨p,hp,hD,hBound⟩ := outside_supply_inequality hn hU hCard
    (C := 4) (W := 2*B+4+2*M) (by decide) (by omega) hPrime hBalance hCross hLarge
  exact ⟨p,hp,hD,by omega⟩

/-- At exponent at least 64 and with all three bases at least 256, the
two internal components cost only two copies in the uniform bound. -/
theorem outside_supply_of_sixtyfour {n B : ℕ} {U : Finset ℕ}
    (hn : 0 < n) (hU : U ⊆ n.primeFactors.erase 2) (hCard : U.card ≤ 3)
    (hPrime : ∀ p ∈ U, p.Prime ∧ 256 ≤ p)
    (hBalance : ∀ p ∈ U, n.factorization p ≤ B +
      ∑ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q).factorization p)
    (hCross : ∀ p ∈ U, ∀ q ∈ U, q ≠ p → (q^(p-1)-1).factorization p ≤ 1)
    (hLarge : ∃ p ∈ U, 64 ≤ n.factorization p) :
    ∃ p ∈ U, 64 ≤ n.factorization p ∧
      64 ≤ B+2+(∑ q ∈ (n.primeFactors.erase 2) \ U,
        (1+q^n.factorization q).factorization p) := by
  obtain ⟨p,hp,hD,hBound⟩ := outside_supply_inequality hn hU hCard
    (C := 256) (W := 64) (by decide) (by decide) hPrime hBalance hCross hLarge
  exact ⟨p,hp,hD,by omega⟩

#print axioms outside_supply_of_large_demand
#print axioms outside_supply_of_sixtyfour

end Erdos1052FermatCrossSupply
