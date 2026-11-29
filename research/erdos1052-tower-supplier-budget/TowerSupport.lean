import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2
import Mathlib.Tactic

/-! Distinct primitive primes from every layer of a fixed prime-power tower. -/

namespace Erdos1052TowerSupport

private lemma layer {b p j h : ℕ} (bp : 0 < b) (prime : p.Prime) (p2 : p ≠ 2)
    (jl : (if b = 1 ∧ p = 3 then 2 else 1) ≤ j) (jh : j ≤ h) :
    ∃ q ∈ (2 ^ (b * p ^ h) + 1).primeFactors,
      p ^ j ∣ q - 1 ∧ orderOf (-((2 ^ b : ℕ) : ZMod q)) = p ^ j := by
  let x : ℕ := 2 ^ b
  have jp : 0 < j := by split at jl <;> omega
  have je : j - 1 + 1 = j := by omega
  have odd := prime.odd_of_ne_two p2
  have x2 : 2 ≤ x := Nat.le_self_pow bp.ne' 2
  have xe : Even x := (by decide : Even 2).pow_of_ne_zero bp.ne'
  have eligible : 3 ≤ x ^ (p ^ (j - 1)) ∨ 4 ≤ p := by
    by_contra! bad
    have p3 : p = 3 := by have := prime.two_le; omega
    have epos : 0 < p ^ (j - 1) := pow_pos prime.pos _
    have eq : x ^ (p ^ (j - 1)) = 2 ^ (b * p ^ (j - 1)) := by simp [x, pow_mul]
    have ep : b * p ^ (j - 1) ≤ 1 := by
      by_contra! big
      have lower := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ b * p ^ (j - 1) by omega)
      rw [eq] at bad
      omega
    have b1 : b = 1 := by
      have le : b * 1 ≤ b * p ^ (j - 1) := Nat.mul_le_mul_left b epos
      omega
    have j1 : j = 1 := by
      have pn : p ^ (j - 1) ≤ 1 := by simpa [b1] using ep
      by_contra hne
      have lower := Nat.pow_le_pow_right prime.pos (show 1 ≤ j - 1 by omega)
      rw [pow_one, p3] at lower
      rw [p3] at pn
      omega
    simp [p3, b1, j1] at jl
  obtain ⟨q, qp, new, ord, dvd⟩ := SeedTower.primitive_layer x2 xe prime odd eligible
  rw [je] at new ord dvd
  have exponent : p ^ h = p ^ j * p ^ (h - j) := by
    rw [← pow_add, Nat.add_sub_of_le jh]
  have extend : x ^ (p ^ j) + 1 ∣ x ^ (p ^ h) + 1 := by
    rw [exponent, pow_mul]
    simpa using (show Odd (p ^ (h - j)) from odd.pow).nat_add_dvd_pow_add_pow (x ^ (p ^ j)) 1
  have total : x ^ (p ^ h) = 2 ^ (b * p ^ h) := by simp [x, pow_mul]
  rw [total] at extend
  exact ⟨q, Nat.mem_primeFactors.mpr ⟨qp, new.trans extend, by positivity⟩, dvd, ord⟩

/-- The seed has a distinct prime congruent to 1 modulo p in every nonexceptional layer. -/
theorem layer_count {b p h : ℕ} (bp : 0 < b) (prime : p.Prime) (p2 : p ≠ 2) :
    h - (if b = 1 ∧ p = 3 then 1 else 0) ≤
      ((2 ^ (b * p ^ h) + 1).primeFactors.filter (fun q => p ∣ q - 1)).card := by
  classical
  let lo := if b = 1 ∧ p = 3 then 2 else 1
  let indices := Finset.Icc lo h
  let targets := (2 ^ (b * p ^ h) + 1).primeFactors.filter (fun q => p ∣ q - 1)
  have all (j : indices) :
      ∃ q ∈ targets, orderOf (-((2 ^ b : ℕ) : ZMod q)) = p ^ j.val := by
    have bounds := Finset.mem_Icc.mp j.property
    obtain ⟨q, qm, dvd, order⟩ := layer bp prime p2 bounds.1 bounds.2
    have jp : j.val ≠ 0 := by
      have positive : 0 < lo := by dsimp [lo]; split <;> omega
      omega
    exact ⟨q, Finset.mem_filter.mpr ⟨qm, (dvd_pow_self p jp).trans dvd⟩, order⟩
  choose q mem order using all
  let f : indices → targets := fun j => ⟨q j, mem j⟩
  have injective : Function.Injective f := by
    intro i j hq
    have qe : q i = q j := congrArg Subtype.val hq
    have left := order i
    rw [qe] at left
    have same := left.symm.trans (order j)
    apply Subtype.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (ne_of_lt (Nat.pow_lt_pow_right prime.one_lt hlt)) same
    · exact (ne_of_gt (Nat.pow_lt_pow_right prime.one_lt hgt)) same
  have card := Finset.card_le_card_of_injective injective
  have cardIndices : indices.card = h - (if b = 1 ∧ p = 3 then 1 else 0) := by
    simp only [indices, Nat.card_Icc, lo]
    split <;> omega
  rwa [cardIndices] at card

/-- All layer primes can be counted directly from the p-valuation of the exponent. -/
theorem exponent_valuation_count {a p : ℕ} (ap : 0 < a) (prime : p.Prime) (p2 : p ≠ 2) :
    a.factorization p - (if a = 3 ^ a.factorization p ∧ p = 3 then 1 else 0) ≤
      ((2 ^ a + 1).primeFactors.filter (fun q => p ∣ q - 1)).card := by
  let k := a.factorization p
  obtain ⟨b, shape⟩ := Nat.ordProj_dvd a p
  change a = p ^ k * b at shape
  have bp : 0 < b := by
    by_contra! h
    have b0 : b = 0 := by omega
    simp [b0] at shape
    omega
  have main := layer_count (h := k) bp prime p2
  rw [mul_comm b, ← shape] at main
  have exc : (b = 1 ∧ p = 3) ↔ (a = 3 ^ k ∧ p = 3) := by
    constructor
    · rintro ⟨rfl, rfl⟩
      simp_all
    · rintro ⟨ha, rfl⟩
      refine ⟨Nat.mul_left_cancel (pow_pos (by decide : 0 < 3) k) ?_, rfl⟩
      rw [← shape, ha, mul_one]
  simpa [exc, k] using main

/-- A layer prime with q ≡ 1 (mod p) cannot supply p through q^e+1. -/
theorem not_supplier {p q e : ℕ} (prime : p.Prime) (p2 : p ≠ 2) (qp : 0 < q)
    (dvd : p ∣ q - 1) : ¬ p ∣ q ^ e + 1 := by
  have qc : (q : ZMod p) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff q 1 p).mpr ((Nat.modEq_iff_dvd' qp).mpr dvd).symm
  intro supply
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr supply
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, qc, one_pow, ← Nat.cast_one,
    ← Nat.cast_add] at zero
  have pdiv := (ZMod.natCast_eq_zero_iff _ _).mp zero
  exact p2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp pdiv)

end Erdos1052TowerSupport

#print axioms Erdos1052TowerSupport.layer_count
#print axioms Erdos1052TowerSupport.exponent_valuation_count
#print axioms Erdos1052TowerSupport.not_supplier
