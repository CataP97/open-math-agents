import Mathlib

/-!
# Density-zero prime valuation failures in fixed binomial windows

A finite residue argument handles any fixed set of primes. The two-block
application is the small-prime hypothesis in @kaleidoKurt's PR #40935.
For the classical small-prime approach, see Carl Pomerance, *Divisors of
the Middle Binomial Coefficient*, Lemma 2 and Theorems 2 and 4.
-/

namespace Erdos396SmallPrimeDensity

open Finset

private def digit (n p j : ℕ) : ℕ := n / p ^ j % p

private theorem top_digit_is_carry {n p j : ℕ} (hp : 2 ≤ p)
    (hd : digit n p j = p - 1) :
    p ^ (j + 1) ≤ n % p ^ (j + 1) + n % p ^ (j + 1) := by
  have hdiv : n % p ^ (j + 1) / p ^ j = p - 1 := by
    rw [pow_succ, Nat.mod_mul_right_div_self]
    exact hd
  have hlo := Nat.div_mul_le_self (n % p ^ (j + 1)) (p ^ j)
  rw [hdiv] at hlo
  calc
    p ^ (j + 1) = p * p ^ j := pow_succ' _ _
    _ ≤ ((p - 1) + (p - 1)) * p ^ j := Nat.mul_le_mul_right _ (by omega)
    _ = (p - 1) * p ^ j + (p - 1) * p ^ j := Nat.add_mul _ _ _
    _ ≤ _ := Nat.add_le_add hlo hlo

private theorem top_digit_count_le_supply {p : ℕ} (hp : p.Prime) (n B : ℕ) :
    ((range B).filter fun j => digit n p j = p - 1).card ≤ n.centralBinom.factorization p := by
  let L := B + n + n + 2
  have hlog : Nat.log p (n + n) < L :=
    (Nat.log_le_self p (n + n)).trans_lt (by dsimp [L]; omega)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  apply card_le_card_of_injOn (fun j : ℕ => j + 1)
  · intro j hj
    obtain ⟨hj, hd⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by change 1 ≤ j + 1; omega, ?_⟩, top_digit_is_carry hp.two_le hd⟩
    change j + 1 < L
    have hjB := mem_range.mp hj
    dsimp [L]
    omega
  · intro j _ l _ h
    change j + 1 = l + 1 at h
    omega

private def avoidTop (p : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | b + 1 => (range (p - 1) ×ˢ avoidTop p b).image fun x => p * x.2 + x.1

private theorem card_avoidTop_le (p B : ℕ) : (avoidTop p B).card ≤ (p - 1) ^ B := by
  induction B with
  | zero => simp [avoidTop]
  | succ b ih =>
    rw [avoidTop, pow_succ']
    exact card_image_le.trans (by
      rw [card_product, card_range]
      exact Nat.mul_le_mul_left _ ih)

private theorem mem_avoidTop_of_digits {p B x : ℕ} (hp : 2 ≤ p) (hx : x < p ^ B)
    (h : ∀ j < B, digit x p j ≠ p - 1) : x ∈ avoidTop p B := by
  induction B generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    simp [avoidTop, show x = 0 by omega]
  | succ b ih =>
    have hq : x / p < p ^ b := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
      rwa [← pow_succ])
    have ht (j : ℕ) (hj : j < b) : digit (x / p) p j ≠ p - 1 := by
      simpa only [digit, Nat.div_div_eq_div_mul, ← pow_succ'] using h (j + 1) (by omega)
    have hd : x % p < p - 1 := by
      have hne : x % p ≠ p - 1 := by simpa [digit] using h 0 (Nat.succ_pos b)
      have hmod := Nat.mod_lt x (show 0 < p by omega)
      omega
    rw [avoidTop]
    exact mem_image.mpr ⟨(x % p, x / p), mem_product.mpr ⟨mem_range.mpr hd, ih hq ht⟩,
      Nat.div_add_mod x p⟩

private def blockResidues (p s B : ℕ) : Finset ℕ :=
  (range (p ^ s) ×ˢ avoidTop p B).image fun x => p ^ s * x.2 + x.1

private theorem card_blockResidues_le (p s B : ℕ) :
    (blockResidues p s B).card ≤ p ^ s * (p - 1) ^ B := by
  exact card_image_le.trans (by
    rw [card_product, card_range]
    exact Nat.mul_le_mul_left _ (card_avoidTop_le p B))

private theorem digit_mod_pow {p B n j : ℕ} (hj : j < B) :
    digit (n % p ^ B) p j = digit n p j := by
  unfold digit
  rw [← Nat.sub_add_cancel hj.le, pow_add, Nat.mod_mul_left_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))

private theorem mem_blockResidues_of_digits {p B n s : ℕ} (hp : 2 ≤ p)
    (h : ∀ j < B, digit n p (s + j) ≠ p - 1) :
    n % p ^ (s + B) ∈ blockResidues p s B := by
  let x := n % p ^ (s + B)
  let y := x / p ^ s
  have hy : y = n / p ^ s % p ^ B := by
    dsimp [y, x]
    rw [pow_add, Nat.mod_mul_right_div_self]
  have hp0 : 0 < p := by omega
  have hYLt : y < p ^ B := hy ▸ Nat.mod_lt _ (pow_pos hp0 _)
  have hYgood (j : ℕ) (hj : j < B) : digit y p j ≠ p - 1 := by
    rw [hy, digit_mod_pow hj]
    simpa only [digit, Nat.div_div_eq_div_mul, ← pow_add] using h j hj
  refine mem_image.mpr ⟨(x % p ^ s, y), mem_product.mpr ⟨?_, ?_⟩, Nat.div_add_mod x (p ^ s)⟩
  · exact mem_range.mpr (Nat.mod_lt _ (pow_pos hp0 _))
  · exact mem_avoidTop_of_digits hp hYLt hYgood

private theorem exists_block_if_supply_small {p n B K : ℕ} (hp : p.Prime) (hB : 0 < B)
    (hSupply : n.centralBinom.factorization p < K) :
    ∃ i ∈ range K, ∀ j < B, digit n p (i * B + j) ≠ p - 1 := by
  classical
  by_contra! no
  have hit (i : Fin K) : ∃ j, j < B ∧ digit n p (i.val * B + j) = p - 1 :=
    no _ (mem_range.mpr i.isLt)
  choose f hf hHit using hit
  let g (i : Fin K) := i.val * B + f i
  have hCard : (univ : Finset (Fin K)).card ≤
      ((range (K * B)).filter fun j => digit n p j = p - 1).card := by
    apply card_le_card_of_injOn g
    · intro i _
      have hEnd := Nat.mul_le_mul_right B (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at hEnd
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp [g]; have := hf i; omega), hHit i⟩
    · intro i _ j _ hEq
      have hg (l : Fin K) : g l / B = l.val := by
        dsimp [g]
        rw [Nat.mul_comm l.val, Nat.mul_add_div hB, Nat.div_eq_of_lt (hf l), Nat.add_zero]
      exact Fin.ext ((hg i).symm.trans ((congrArg (fun m => m / B) hEq).trans (hg j)))
  have hS := hCard.trans (top_digit_count_le_supply hp n (K * B))
  simp only [card_univ, Fintype.card_fin] at hS
  exact (not_le_of_gt hSupply) hS

private theorem card_periodic_le (R : Finset ℕ) (M N : ℕ) :
    ((range N).filter fun n => n % M ∈ R).card ≤ (N / M + 1) * R.card := by
  rw [← card_range (n := N / M + 1), ← card_product]
  apply card_le_card_of_injOn (fun n : ℕ => (n / M, n % M))
  · intro n hn
    obtain ⟨hn, hR⟩ := mem_filter.mp hn
    have hq := Nat.div_le_div_right (c := M) (Nat.le_of_lt (mem_range.mp hn))
    exact mem_product.mpr ⟨mem_range.mpr (by
      change n / M < N / M + 1
      omega), hR⟩
  · intro n _ m _ h
    rw [← Nat.div_add_mod n M, ← Nat.div_add_mod m M, Prod.mk.inj h |>.1, Prod.mk.inj h |>.2]

theorem scaled_card_periodic_le (R : Finset ℕ) {M N C : ℕ}
    (hN : M ≤ N) (hR : 2 * C * R.card ≤ M) :
    C * ((range N).filter fun n => n % M ∈ R).card ≤ N := by
  have hh := Nat.mul_le_mul_left (2 * C) (card_periodic_le R M N)
  have ht := Nat.mul_le_mul_left (N / M + 1) hR
  have hu := Nat.div_mul_le_self N M
  have hUpper : (N / M + 1) * M ≤ 2 * N := by
    rw [Nat.add_mul, one_mul]
    omega
  have hh' : 2 * (C * ((range N).filter fun n => n % M ∈ R).card) ≤
      (N / M + 1) * (2 * C * R.card) := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hh
  exact Nat.le_of_mul_le_mul_left (hh'.trans (ht.trans hUpper)) (by decide)

/-- Residues of parameters whose images lie in a prescribed residue set. -/
def residuePreimage (p : ℕ) (f : ℕ → ℕ) (b : ℕ) (R : Finset ℕ) : Finset ℕ :=
  (range (p^b)).filter fun t => f t % p^b ∈ R

/-- A congruence-preserving sequence whose fibers modulo powers of a
fixed prime have a cardinality bound independent of the modulus. -/
structure PeriodicFiberBound (p : ℕ) (f : ℕ → ℕ) (D : ℕ) : Prop where
  periodic : ∀ b t, f (t % p^b) % p^b = f t % p^b
  card : ∀ b R, (residuePreimage p f b R).card ≤ D * R.card

theorem scaled_card_periodic_le_along {p : ℕ} (hp : p.Prime) {f : ℕ → ℕ} {D : ℕ}
    (hF : PeriodicFiberBound p f D) (R : Finset ℕ) {b N C : ℕ}
    (hN : p^b ≤ N) (hR : 2 * (C * D) * R.card ≤ p^b) :
    C * ((range N).filter fun t => f t % p^b ∈ R).card ≤ N := by
  let pre := residuePreimage p f b R
  have hEq : ((range N).filter fun t => f t % p^b ∈ R) =
      ((range N).filter fun t => t % p^b ∈ pre) := by
    ext t
    simp [pre,residuePreimage,hF.periodic,Nat.mod_lt _ (pow_pos hp.pos b)]
  rw [hEq]
  apply scaled_card_periodic_le pre hN
  calc
    _ ≤ 2 * C * (D * R.card) := Nat.mul_le_mul_left _ (hF.card b R)
    _ = 2 * (C * D) * R.card := by ring
    _ ≤ _ := hR

private theorem periodic_fiber_id (p : ℕ) : PeriodicFiberBound p id 1 := by
  refine ⟨fun _ _ => by simp,?_⟩
  intro b R
  rw [one_mul]
  apply card_le_card
  intro t ht
  obtain ⟨hi,hR⟩ := mem_filter.mp ht
  simpa [id,Nat.mod_eq_of_lt (mem_range.mp hi)] using hR

private theorem linear_pow_le (u B : ℕ) : (B + u) * u ^ B ≤ u * (u + 1) ^ B := by
  induction B with
  | zero => simp
  | succ b ih =>
    have h : (b + 1 + u) * u ≤ (b + u) * (u + 1) := by
      nlinarith only [Nat.zero_le b]
    calc
      _ = ((b + 1 + u) * u) * u ^ b := by rw [pow_succ']; ring
      _ ≤ ((b + u) * (u + 1)) * u ^ b := Nat.mul_le_mul_right _ h
      _ = ((b + u) * u ^ b) * (u + 1) := by ring
      _ ≤ (u * (u + 1) ^ b) * (u + 1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ, Nat.mul_assoc]

private theorem eventually_small_supply_along {p : ℕ} (hp : p.Prime)
    {f : ℕ → ℕ} {D : ℕ} (hF : PeriodicFiberBound p f D) (K C : ℕ) :
    ∃ L : ℕ, ∀ N ≥ L,
      C * ((range N).filter fun n => (f n).centralBinom.factorization p < K).card ≤ N := by
  classical
  let B := 2 * (C * K * D) * (p - 1) + 1
  have hB : 0 < B := Nat.succ_pos _
  have hp' : 0 < p - 1 := by have := hp.two_le; omega
  have hPower : 2 * (C * K * D) * (p - 1) ^ B ≤ p ^ B := by
    have hLp := linear_pow_le (p - 1) B
    rw [show p - 1 + 1 = p by have := hp.two_le; omega] at hLp
    have hB' : 2 * (C * K * D) * (p - 1) ≤ B + (p - 1) := by dsimp [B]; omega
    have h := (Nat.mul_le_mul_right ((p - 1)^B) hB').trans hLp
    have h' : (p - 1) * (2 * (C * K * D) * (p - 1) ^ B) ≤ (p - 1) * p^B := by
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
    exact Nat.le_of_mul_le_mul_left h' hp'
  let E (N i : ℕ) := (range N).filter fun n => f n % p ^ (i * B + B) ∈ blockResidues p (i * B) B
  refine ⟨p ^ (K * B), fun N hN => ?_⟩
  have hSub : ((range N).filter fun n => (f n).centralBinom.factorization p < K) ⊆ (range K).biUnion (E N) := by
    intro n hn
    obtain ⟨hnR, hnS⟩ := mem_filter.mp hn
    obtain ⟨i, hi, hd⟩ := exists_block_if_supply_small hp hB hnS
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hnR, mem_blockResidues_of_digits hp.two_le hd⟩⟩
  have hScale i (hi : i ∈ range K) : (C * K) * (E N i).card ≤ N := by
    apply scaled_card_periodic_le_along hp hF _
    · apply le_trans (b := p ^ (K * B)) _ hN
      have h := Nat.mul_le_mul_right B (Nat.succ_le_of_lt (mem_range.mp hi))
      rw [Nat.succ_mul] at h
      exact Nat.pow_le_pow_right hp.pos h
    · calc
        _ ≤ 2 * (C * K * D) * (p ^ (i * B) * (p - 1) ^ B) :=
          Nat.mul_le_mul_left _ (card_blockResidues_le _ _ _)
        _ = p ^ (i * B) * (2 * (C * K * D) * (p - 1) ^ B) := by ring
        _ ≤ p ^ (i * B) * p ^ B := Nat.mul_le_mul_left _ hPower
        _ = _ := (pow_add _ _ _).symm
  by_cases hK : K = 0
  · simp [hK]
  have hsum : (C * K) * ((range K).biUnion (E N)).card ≤ K * N := by
    calc
      _ ≤ (C * K) * ∑ i ∈ range K, (E N i).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i ∈ range K, (C * K) * (E N i).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ range K, N := sum_le_sum hScale
      _ = _ := by simp
  have hfinal : K * (C * ((range K).biUnion (E N)).card) ≤ K * N := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hsum
  exact (Nat.mul_le_mul_left _ (card_le_card hSub)).trans
    (Nat.le_of_mul_le_mul_left hfinal (Nat.pos_of_ne_zero hK))

private theorem eventually_large_demand_along {p : ℕ} (hp : p.Prime)
    {f : ℕ → ℕ} {D : ℕ} (hF : PeriodicFiberBound p f D) (W C : ℕ) :
    ∃ K L : ℕ, ∀ N ≥ L,
      C * ((range N).filter fun n => W * K < ((f n).descFactorial W).factorization p).card ≤ N := by
  classical
  let K := 2 * (C * D) * W + W + 1
  have hBig : K < p ^ K :=
    (show K < 2 ^ K from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp.two_le K)
  have hWK : W ≤ K := by dsimp [K]; omega
  have hCK : 2 * (C * D) * W ≤ K := by dsimp [K]; omega
  refine ⟨K, p ^ K, fun N hN => ?_⟩
  have hSub : ((range N).filter fun n => W * K < ((f n).descFactorial W).factorization p) ⊆
      ((range N).filter fun n => f n % p ^ K ∈ range W) := by
    intro n hn
    obtain ⟨hnR, hBigDem⟩ := mem_filter.mp hn
    have hWn : W ≤ f n := by
      by_contra! h
      simp [Nat.descFactorial_of_lt h] at hBigDem
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod
      (fun i hi => (Nat.sub_pos_of_lt ((mem_range.mp hi).trans_le hWn)).ne'),
      Finsupp.finsetSum_apply] at hBigDem
    have hHit : ∃ i ∈ range W, K < (f n-i).factorization p := by
      by_contra! hNone
      have h := sum_le_card_nsmul (range W) (fun i => (f n-i).factorization p) K hNone
      simp only [card_range, nsmul_eq_mul] at h
      exact (not_lt_of_ge h) hBigDem
    obtain ⟨i, hi, hiV⟩ := hHit
    have hiW := mem_range.mp hi
    have hiLT := hiW.trans_le hWn
    have hiD := (hp.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt hiLT).ne').mpr hiV.le
    have hMod : i % p ^ K = f n % p ^ K := Nat.modEq_of_dvd' hiLT.le hiD
    rw [Nat.mod_eq_of_lt (hiW.trans_le (hWK.trans hBig.le))] at hMod
    exact mem_filter.mpr ⟨hnR, hMod ▸ hi⟩
  refine (Nat.mul_le_mul_left C (card_le_card hSub)).trans
    (scaled_card_periodic_le_along hp hF (range W) hN ?_)
  rw [card_range]
  exact hCK.trans hBig.le

theorem eventually_fixed_prime_along {p : ℕ} (hp : p.Prime)
    {f : ℕ → ℕ} {D : ℕ} (hF : PeriodicFiberBound p f D) (W C : ℕ) :
    ∃ L : ℕ, ∀ N ≥ L, C * ((range N).filter fun n =>
      (f n).centralBinom.factorization p < ((f n).descFactorial W).factorization p).card ≤ N := by
  classical
  obtain ⟨K, L₁, hDemand⟩ := eventually_large_demand_along hp hF W (2 * C)
  obtain ⟨L₂, hSupply⟩ := eventually_small_supply_along hp hF (W * K) (2 * C)
  refine ⟨max L₁ L₂, fun N hN => ?_⟩
  let S := (range N).filter fun n => (f n).centralBinom.factorization p < W * K
  let D := (range N).filter fun n => W * K < ((f n).descFactorial W).factorization p
  let F := (range N).filter fun n => (f n).centralBinom.factorization p < ((f n).descFactorial W).factorization p
  have hin : F ⊆ S ∪ D := by
    intro n hn
    obtain ⟨hnR, hnLt⟩ := mem_filter.mp hn
    by_cases hd : W * K < ((f n).descFactorial W).factorization p
    · exact mem_union_right _ (mem_filter.mpr ⟨hnR, hd⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hnR, by omega⟩)
  have hsum := Nat.mul_le_mul_left (2 * C) ((card_le_card hin).trans (card_union_le S D))
  rw [Nat.mul_add, Nat.mul_assoc] at hsum
  have hs : 2 * C * S.card ≤ N := hSupply N ((le_max_right _ _).trans hN)
  have hd : 2 * C * D.card ≤ N := hDemand N ((le_max_left _ _).trans hN)
  change C * F.card ≤ N
  omega

/-- Combine relative density estimates for finitely many primes. -/
theorem finite_prime_failures_density_zero_of_each (P : Finset ℕ) (f : ℕ → ℕ) (W C : ℕ)
    (hEach : ∀ p ∈ P, ∃ L : ℕ, ∀ N ≥ L,
      (C * P.card) * ((range N).filter fun n =>
        (f n).centralBinom.factorization p < ((f n).descFactorial W).factorization p).card ≤ N) :
    ∃ L : ℕ, ∀ N ≥ L, C * ((range N).filter fun n => ∃ p ∈ P,
      (f n).centralBinom.factorization p < ((f n).descFactorial W).factorization p).card ≤ N := by
  classical
  by_cases hEmpty : P = ∅
  · subst P
    exact ⟨0, by simp⟩
  choose L hL using hEach
  -- The witness function can depend on the membership proof.
  let cutoff (p : ℕ) := if hp : p ∈ P then L p hp else 0
  refine ⟨P.sup cutoff, fun N hN => ?_⟩
  let F (p : ℕ) := (range N).filter fun n =>
    (f n).centralBinom.factorization p < ((f n).descFactorial W).factorization p
  have hSub : ((range N).filter fun n => ∃ p ∈ P,
      (f n).centralBinom.factorization p < ((f n).descFactorial W).factorization p) ⊆ P.biUnion F := by
    intro n hn
    obtain ⟨hnR, p, hp, hbad⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hnR, hbad⟩⟩
  have hTotal : (C * P.card) * (P.biUnion F).card ≤ P.card * N := by
    calc
      _ ≤ (C * P.card) * ∑ p ∈ P, (F p).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p ∈ P, (C * P.card) * (F p).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _p ∈ P, N := by
        apply sum_le_sum
        intro p hp
        have h := (Finset.le_sup (s := P) (f := cutoff) hp).trans hN
        exact hL p hp N (by simpa [cutoff, hp] using h)
      _ = _ := by simp
  have hScaled : P.card * (C * (P.biUnion F).card) ≤ P.card * N := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hTotal
  exact (Nat.mul_le_mul_left _ (card_le_card hSub)).trans
    (Nat.le_of_mul_le_mul_left hScaled (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)))

/-- For any fixed window width and finite prime set, the endpoints failing
any of those prime comparisons have density zero. -/
theorem finite_prime_failures_density_zero (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (W C : ℕ) :
    ∃ L : ℕ, ∀ N ≥ L, C * ((range N).filter fun n => ∃ p ∈ P,
      n.centralBinom.factorization p < (n.descFactorial W).factorization p).card ≤ N :=
  finite_prime_failures_density_zero_of_each P id W C fun p hp =>
    eventually_fixed_prime_along (hP p hp) (periodic_fiber_id p) W (C * P.card)

set_option maxHeartbeats 700000 in
/-- The exact small-prime hypothesis of the two length-nine window reduction. -/
theorem paired_nine_small_prime_failures : (by
  classical
  exact ∀ C : ℕ, ∃ L : ℕ, ∀ N ≥ L,
    C * ((range N).filter (fun m => ∃ p : ℕ, p.Prime ∧ p ≤ 17 ∧
      (m + 9).centralBinom.factorization p <
        (m.descFactorial 9).factorization p + ((m + 9).descFactorial 9).factorization p)).card ≤ N) := by
  classical
  intro C
  let P := (range 18).filter Nat.Prime
  obtain ⟨L, hL⟩ := finite_prime_failures_density_zero P (fun p hp => (mem_filter.mp hp).2) 18 (4 * C)
  refine ⟨max L (max 9 (18 * C)), fun N hN => ?_⟩
  let F := (range N).filter (fun m => ∃ p : ℕ, p.Prime ∧ p ≤ 17 ∧
    (m + 9).centralBinom.factorization p <
      (m.descFactorial 9).factorization p + ((m + 9).descFactorial 9).factorization p)
  let E := F.filter (fun m => 9 ≤ m)
  let Q := (range (N + 9)).filter fun n => ∃ p ∈ P,
    n.centralBinom.factorization p < (n.descFactorial 18).factorization p
  have hMap : E.card ≤ Q.card := by
    apply card_le_card_of_injOn (fun m : ℕ => m + 9)
    · intro m hm
      obtain ⟨hm, hm9⟩ := mem_filter.mp hm
      obtain ⟨hmN, p, hp, hp17, hFail⟩ := mem_filter.mp hm
      refine mem_filter.mpr ⟨mem_range.mpr (by
        change m + 9 < N + 9
        exact Nat.add_lt_add_right (mem_range.mp hmN) 9),
        p, mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩, ?_⟩
      change (m + 9).centralBinom.factorization p < ((m + 9).descFactorial 18).factorization p
      have hProd := Nat.descFactorial_mul_descFactorial (n := m + 9) (show 9 ≤ 18 by decide)
      rw [show m + 9 - 9 = m by omega, show (18 : ℕ) - 9 = 9 by decide] at hProd
      rw [← hProd, Nat.factorization_mul (Nat.descFactorial_pos.mpr hm9).ne'
        (Nat.descFactorial_pos.mpr (Nat.le_add_left 9 m)).ne', Finsupp.coe_add, Pi.add_apply]
      exact hFail
    · intro a _ b _ hab
      change a + 9 = b + 9 at hab
      omega
  have hTail : 4 * C * E.card ≤ N + 9 :=
    (Nat.mul_le_mul_left _ hMap).trans (hL (N + 9) (by omega))
  have hPrefix : (F.filter fun m => ¬9 ≤ m).card ≤ 9 := by
    rw [← card_range (n := 9)]
    exact card_le_card (fun m hm => mem_range.mpr (Nat.lt_of_not_ge (mem_filter.mp hm).2))
  have hSplit := card_filter_add_card_filter_not (s := F) (fun m => 9 ≤ m)
  change E.card + (F.filter fun m => ¬9 ≤ m).card = F.card at hSplit
  have hNlarge : 9 ≤ N ∧ 18 * C ≤ N := by omega
  have hTailScaled : 2 * (C * E.card) ≤ N := by
    have hh : 2 * (2 * (C * E.card)) ≤ N + 9 := calc
      _ = 4 * C * E.card := by ring
      _ ≤ _ := hTail
    omega
  have hPrefScaled : 2 * (C * (F.filter fun m => ¬9 ≤ m).card) ≤ N := by
    have hh := Nat.mul_le_mul_left (2 * C) hPrefix
    have heq : 2 * C * 9 = 18 * C := by ring
    rw [heq, Nat.mul_assoc] at hh
    exact hh.trans hNlarge.2
  change C * F.card ≤ N
  rw [← hSplit, Nat.mul_add]
  omega

#print axioms eventually_fixed_prime_along
#print axioms finite_prime_failures_density_zero_of_each
#print axioms finite_prime_failures_density_zero
#print axioms paired_nine_small_prime_failures

end Erdos396SmallPrimeDensity
