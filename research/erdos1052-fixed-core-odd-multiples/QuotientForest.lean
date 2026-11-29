import QuotientBalance

/-!
The finite path inequality and the least odd child are reused from adammcarter's
Lean proof of Graham's theorem in Erdos1052.erdos_1052.R2.H2.R1.
The present equation has an arbitrary seed and no repeated odd factors.
-/

namespace Erdos1052ExponentAntichain

open Finset

theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

theorem B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

theorem exists_child : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p + 1 ∧ (g p = 1 → ∃ k, p + 1 = 2 ^ k) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2) ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → g p ≤ c) := by
  refine ⟨fun p => Nat.minFac ((p + 1) / 2 ^ (p + 1).factorization 2), fun p => ?_⟩
  beta_reduce
  have hN : p + 1 ≠ 0 := by omega
  have hmul := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
  have hodvd : (p + 1) / 2 ^ (p + 1).factorization 2 ∣ p + 1 := Dvd.intro_left _ hmul
  refine ⟨(Nat.minFac_dvd _).trans hodvd, ?_, ?_, ?_⟩
  · intro h
    have h1 : (p + 1) / 2 ^ (p + 1).factorization 2 = 1 := Nat.minFac_eq_one_iff.mp h
    exact ⟨(p + 1).factorization 2, by rw [h1, mul_one] at hmul; exact hmul.symm⟩
  · intro h
    have ho1 : (p + 1) / 2 ^ (p + 1).factorization 2 ≠ 1 := fun h' => h (Nat.minFac_eq_one_iff.mpr h')
    refine ⟨Nat.minFac_prime ho1, fun h2 => ?_⟩
    have hd := Nat.minFac_dvd ((p + 1) / 2 ^ (p + 1).factorization 2)
    rw [h2] at hd
    exact Nat.not_dvd_ordCompl Nat.prime_two hN hd
  · intro c hc hc2 hcd
    apply Nat.minFac_le_of_dvd hc.two_le
    have h1 : c ∣ 2 ^ (p + 1).factorization 2 * ((p + 1) / 2 ^ (p + 1).factorization 2) := by
      rw [hmul]; exact hcd
    exact (Nat.Coprime.dvd_mul_left
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes hc Nat.prime_two).mpr hc2))).mp h1

def B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

noncomputable def terminals (P : Finset ℕ) : Finset ℕ := by
  classical
  exact P.filter (fun p => ∃ k : ℕ, p + 1 = 2 ^ k)

@[simp] theorem mem_terminals {P : Finset ℕ} {p : ℕ} :
    p ∈ terminals P ↔ p ∈ P ∧ ∃ k : ℕ, p + 1 = 2 ^ k := by
  classical
  simp [terminals]

private theorem supplied_prime_mem {s d : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (he : s * (∏ p ∈ P, (p + 1)) = 2 ^ d * ∏ p ∈ P, p)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ s * (∏ p ∈ P, (p + 1))) : q ∈ P := by
  rw [he] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · exact (hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      (hq.dvd_of_dvd_pow h))).elim
  · obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h
    rwa [((Nat.prime_dvd_prime_iff_eq hq (hP p hp).1).mp hqp)]

theorem quotient_child_mem {s d : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (he : s * (∏ p ∈ P, (p + 1)) = 2 ^ d * ∏ p ∈ P, p)
    {q p : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hp : p ∈ P) (hd : q ∣ p + 1) : q ∈ P :=
  supplied_prime_mem hP he hq hq2 ((hd.trans (dvd_prod_of_mem (· + 1) hp)).mul_left _)

private theorem supplied_prime_square_impossible {s d : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (he : s * (∏ p ∈ P, (p + 1)) = 2 ^ d * ∏ p ∈ P, p)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ¬ q * q ∣ s * (∏ p ∈ P, (p + 1)) := by
  intro hd
  have hqP := supplied_prime_mem hP he hq hq2 ((dvd_mul_right q q).trans hd)
  rw [he, ← mul_prod_erase P (fun p : ℕ => p) hqP, mul_left_comm] at hd
  have h1 := Nat.dvd_of_mul_dvd_mul_left hq.pos hd
  rcases hq.dvd_mul.mp h1 with h | h
  · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
  · obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h
    have heq := (Nat.prime_dvd_prime_iff_eq hq (hP p (mem_of_mem_erase hp)).1).mp hqp
    exact (ne_of_mem_erase hp) heq.symm

theorem quotient_parent_unique {s d : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (he : s * (∏ p ∈ P, (p + 1)) = 2 ^ d * ∏ p ∈ P, p)
    {q p r : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hp : p ∈ P) (hr : r ∈ P) (hdp : q ∣ p + 1) (hdr : q ∣ r + 1) : p = r := by
  by_contra hn
  have hpair : ({p, r} : Finset ℕ) ⊆ P := by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hp
    · rw [mem_singleton.mp hq]
      exact hr
  have hprod := prod_dvd_prod_of_subset _ _ (· + 1) hpair
  rw [prod_pair hn] at hprod
  exact supplied_prime_square_impossible hP he hq hq2
    (((mul_dvd_mul hdp hdr).trans hprod).mul_left _)

theorem terminal_abundance {s d : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (he : s * (∏ p ∈ P, (p + 1)) = 2 ^ d * ∏ p ∈ P, p)
    (β : ℕ → ℚ) (hβ : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p)
    (hstep : ∀ p ∈ P, ∀ q ∈ P, q ∣ p + 1 → (1 + 1 / (q : ℚ)) * β p ≤ β q) :
    abundance P ≤ ∏ q ∈ terminals P, β q := by
  classical
  obtain ⟨g, hg⟩ := exists_child
  have hf : P.filter (fun p => g p ∉ P) = terminals P := by
    ext p
    simp only [mem_filter, mem_terminals, and_congr_right_iff]
    intro hp
    constructor
    · intro hn
      by_cases h : g p = 1
      · exact (hg p).2.1 h
      · obtain ⟨hprime, h2⟩ := (hg p).2.2.1 h
        exact (hn (quotient_child_mem hP he hprime h2 hp (hg p).1)).elim
    · rintro ⟨k, hk⟩ hgp
      have hd := (hg p).1
      rw [hk] at hd
      have heq := (Nat.prime_dvd_prime_iff_eq (hP _ hgp).1 Nat.prime_two).mp
        ((hP _ hgp).1.dvd_of_dvd_pow hd)
      exact (hP _ hgp).2 heq
  have hlt : ∀ p ∈ P, g p ∈ P → g p < p := by
    intro p hp hgp
    have hd := shift_dvd (hP _ hgp).1 (hP _ hgp).2 (hP _ hp).1 (hP _ hp).2 (hg p).1
    have hle := Nat.le_of_dvd (Nat.succ_pos p) hd
    have := (hP _ hgp).1.two_le
    omega
  have hinj : ∀ p ∈ P, ∀ r ∈ P, g p ∈ P → g p = g r → p = r := by
    intro p hp r hr hgp eq
    exact quotient_parent_unique hP he (hP _ hgp).1 (hP _ hgp).2 hp hr (hg p).1
      (eq ▸ (hg r).1)
  rw [← hf, abundance]
  exact path_bound g β P.card P rfl (fun p hp => (hP p hp).1.pos) hlt hinj hβ
    (fun p hp hgp => hstep p hp (g p) hgp (hg p).1)

theorem mersenne_exponent_prime {p k : ℕ} (hp : p.Prime) (hk : p + 1 = 2 ^ k) :
    k.Prime := by
  apply Nat.Prime.of_mersenne
  simpa [mersenne, ← hk] using hp

theorem terminal_spacing {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hLarge : ∀ p ∈ P, 3 < p) :
    ∀ p ∈ terminals P, ∀ q ∈ terminals P, p < q → 4 * p + 3 ≤ q := by
  intro p hp q hq hlt
  obtain ⟨hpP, m, hm⟩ := mem_terminals.mp hp
  obtain ⟨hqP, n, hn⟩ := mem_terminals.mp hq
  have hm2 : m ≠ 2 := by intro eq; rw [eq] at hm; have := hLarge _ hpP; omega
  have hn2 : n ≠ 2 := by intro eq; rw [eq] at hn; have := hLarge _ hqP; omega
  have hmo := (mersenne_exponent_prime (hP _ hpP) hm).odd_of_ne_two hm2
  have hno := (mersenne_exponent_prime (hP _ hqP) hn).odd_of_ne_two hn2
  have hmn : m < n := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
    rw [← hm, ← hn] at hpow
    omega
  obtain ⟨i, hi⟩ := hmo
  obtain ⟨j, hj⟩ := hno
  have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show m + 2 ≤ n by omega)
  rw [pow_add, ← hm, ← hn] at hpow
  norm_num at hpow
  omega

def tail (L : ℕ) : ℚ := 3 * ((L : ℚ) + 1) / (3 * ((L : ℚ) + 1) - 8)

private theorem tail_antitone {L q : ℕ} (hL : 4 ≤ L) (hLq : L ≤ q) : tail q ≤ tail L := by
  have hL' : (4 : ℚ) ≤ L := by exact_mod_cast hL
  have hLq' : (L : ℚ) ≤ q := by exact_mod_cast hLq
  unfold tail
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem terminal_product_bound (U : Finset ℕ) (L : ℕ) (hL : 4 ≤ L)
    (hU : ∀ p ∈ U, L ≤ p)
    (hspace : ∀ p ∈ U, ∀ q ∈ U, p < q → 4 * p + 3 ≤ q) :
    (∏ p ∈ U, B p) ≤ tail L := by
  induction U using Finset.strongInduction generalizing L with
  | H U ih =>
    by_cases hn : U.Nonempty
    · let p := U.min' hn
      have hp := min'_mem U hn
      have hLp := hU p hp
      have p4 : 4 ≤ p := hL.trans hLp
      have p4' : (4 : ℚ) ≤ p := by exact_mod_cast p4
      have hsub : U.erase p ⊂ U := erase_ssubset hp
      have hUpper := ih (U.erase p) hsub (4 * p + 3) (by omega)
        (fun q hq => hspace p hp q (mem_of_mem_erase hq)
          (lt_of_le_of_ne (min'_le _ _ (mem_of_mem_erase hq)) (ne_of_mem_erase hq).symm))
        (fun q hq r hr => hspace q (mem_of_mem_erase hq) r (mem_of_mem_erase hr))
      rw [← mul_prod_erase U B hp]
      refine (mul_le_mul_of_nonneg_left hUpper (show 0 ≤ B p by unfold B; exact div_nonneg (by linarith) (by linarith))).trans ?_
      refine le_trans ?_ (tail_antitone hL hLp)
      have he : tail (4 * p + 3) =
          (3 * ((p : ℚ) + 1)) / (3 * ((p : ℚ) + 1) - 2) := by
        unfold tail
        push_cast
        rw [div_eq_div_iff (by linarith) (by linarith)]
        ring
      rw [he, B, tail, div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
      nlinarith
    · rw [not_nonempty_iff_eq_empty.mp hn, prod_empty, tail]
      have hL' : (4 : ℚ) ≤ L := by exact_mod_cast hL
      rw [le_div_iff₀ (by linarith)]
      linarith

#print axioms Erdos1052ExponentAntichain.quotient_child_mem
#print axioms Erdos1052ExponentAntichain.terminal_abundance
#print axioms Erdos1052ExponentAntichain.terminal_spacing
#print axioms Erdos1052ExponentAntichain.terminal_product_bound

end Erdos1052ExponentAntichain
