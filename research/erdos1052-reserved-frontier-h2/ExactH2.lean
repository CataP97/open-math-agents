import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3_H1_R1_H2_R1

/-! The 23-present, 17-absent case of reduction #51022. The two support
cases and the large binary factor approach are discussed in desk notes #277118
and #305493. The finite enumeration uses the support bounds of #42246.
The extra factor of two in the order argument follows NinthGrowth.extra_two
from reduction a7eb7fa09c. -/

/-! Finite support checker after removing the large binary root in the fixed-exponent-five branch.
The prime-support frontier is adapted from @aroth01 (#42246). The upper and lower abundance
tests use different constants because the magnitude of the removed root is not fixed. -/
namespace FrontierTrial

def trial (v : ℕ) : Bool :=
  if Nat.blt 47 v then Nat.blt 1 (Nat.gcd v 307444891294245705)
  else [3,5,7,11,13,17,19,23,29,31,37,41,43,47].any (fun q => v%q == 0 && Nat.blt q v)

theorem trial_prime {p : ℕ} (hp : p.Prime) : trial p = false := by
  unfold trial
  split
  next h =>
    have large : 47 < p := Nat.blt_eq.mp h
    have hnd : ¬ p ∣ 307444891294245705 := by
      rw [show (307444891294245705 : ℕ) = 3*5*7*11*13*17*19*23*29*31*37*41*43*47 by decide]
      intro hd
      simp only [hp.dvd_mul,or_assoc] at hd
      rcases hd with h3 | h5 | h7 | h11 | h13 | h17 | h19 | h23 | h29 | h31 | h37 | h41 | h43 | h47
      · exact (Nat.not_le_of_lt (by omega : 3<p)) (Nat.le_of_dvd (by decide : 0<3) h3)
      · exact (Nat.not_le_of_lt (by omega : 5<p)) (Nat.le_of_dvd (by decide : 0<5) h5)
      · exact (Nat.not_le_of_lt (by omega : 7<p)) (Nat.le_of_dvd (by decide : 0<7) h7)
      · exact (Nat.not_le_of_lt (by omega : 11<p)) (Nat.le_of_dvd (by decide : 0<11) h11)
      · exact (Nat.not_le_of_lt (by omega : 13<p)) (Nat.le_of_dvd (by decide : 0<13) h13)
      · exact (Nat.not_le_of_lt (by omega : 17<p)) (Nat.le_of_dvd (by decide : 0<17) h17)
      · exact (Nat.not_le_of_lt (by omega : 19<p)) (Nat.le_of_dvd (by decide : 0<19) h19)
      · exact (Nat.not_le_of_lt (by omega : 23<p)) (Nat.le_of_dvd (by decide : 0<23) h23)
      · exact (Nat.not_le_of_lt (by omega : 29<p)) (Nat.le_of_dvd (by decide : 0<29) h29)
      · exact (Nat.not_le_of_lt (by omega : 31<p)) (Nat.le_of_dvd (by decide : 0<31) h31)
      · exact (Nat.not_le_of_lt (by omega : 37<p)) (Nat.le_of_dvd (by decide : 0<37) h37)
      · exact (Nat.not_le_of_lt (by omega : 41<p)) (Nat.le_of_dvd (by decide : 0<41) h41)
      · exact (Nat.not_le_of_lt (by omega : 43<p)) (Nat.le_of_dvd (by decide : 0<43) h43)
      · exact (Nat.not_le_of_lt (by omega : 47<p)) (Nat.le_of_dvd (by decide : 0<47) h47)
    rw [((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd).gcd_eq_one]
    decide
  next =>
    rw [List.any_eq_false]
    intro q hq hc
    have lower : ∀ q ∈ [3,5,7,11,13,17,19,23,29,31,37,41,43,47], 1 < q := by decide
    have hq1 := lower q hq
    rw [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.1) with h | h <;> omega

end FrontierTrial

namespace OMA.FiveLargeRootFrontier

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

/-- The cap on successor factors of three, the base primes that can still divide a successor,
and a finite test refuting impossible states. -/
class Cfg where
  cap : ℕ
  keep : ℕ → Bool
  reject : List ℕ → ℕ → Bool

variable [F : Cfg]

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list that are at most `N`. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

/-- `powMod v f b e` is `b ^ e % v` when `e < 256 ^ f` (eight bits of the exponent at a time, so that the kernel
does the arithmetic on numerals). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

/-- A certificate that the number `v` is not prime: a small proper factor, or the failure of Fermat's test to the
base 2 or 3. -/
def comp (v : ℕ) : Bool :=
  FrontierTrial.trial v ||
    (Nat.blt v (2 ^ 64) &&
      (powMod v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && powMod v 8 3 (v - 1) != 1 % v)))

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => F.keep c && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if F.keep y && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The candidates of the window `[N, 2 * N - 1)`: for `3 ^ j` allowed by the ledger and `d` a product of
distinct open members of `X` with `3 ^ j * d ≤ N`, the only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)`. -/
def candsA (O : List ℕ) (S N : ℕ) : List ℕ :=
  (((List.range (F.cap + 1)).filter (fun j => (3 ^ j * S) % 3 ^ (F.cap + 1) != 0)).flatMap (fun j =>
    (subProdsLe (N / 3 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
def cands (X : List ℕ) (N : ℕ) : List ℕ := candsA (opens X) (succProd X) N

/-- Membership in a list, as a computation on numerals. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

/-- A candidate that needs no attention: zero, certainly not prime, known, or excluded. -/
def dead (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || comp v || memB v X || memB v Y

/-- The least member of a list, if any. -/
def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (min v u)

/-- The least member of `l` that is not dead, with the members of `l` above it (the candidates are looked at in
increasing order, so that the expensive test `comp` is run on few of them). -/
def firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ => none
  | f + 1, l => match minOpt l with
    | none => none
    | some v => if dead X Y v then firstLive X Y f (l.filter (fun u => u != v))
      else some (v, l.filter (fun u => u != v))

/-- The weight of `X` alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 243 * Pi) (244 * S)

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def remaining (M S : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if (3^(k+1)*S) % M == 0 then remaining M S k else k+1

theorem le_remaining {M S j k : ℕ} (hj : j ≤ k) (h : ¬ M ∣ 3^j*S) :
    j ≤ remaining M S k := by
  induction k with
  | zero => simpa [remaining] using hj
  | succ k ih =>
    unfold remaining
    split
    next hval =>
      have ne : j ≠ k + 1 := by
        rintro rfl
        exact h (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hval))
      exact ih (by omega)
    next => exact hj

def ledgerLeftA (S : ℕ) : ℕ := remaining (3^(F.cap+1)) S F.cap

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOkA (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 512 + 1) * 17169973579350260 * S * (N + 1) ^ (O.length + ledgerLeftA S + 1))
      (2 * 2 ^ 512 * 17099604835172352 * Pi * (N - 1) ^ (O.length + ledgerLeftA S) * (N - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool := lowOkA (opens X) (succProd X) X.prod N

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 244 * ∏ p ∈ P, (p + 1) ≤ 2 ^ (m + 1) * 243 * ∏ p ∈ P, p
  lower : 2 ≤ (1 + 1 / (2 : ℚ) ^ m) * (17169973579350260 / 17099604835172352) * ∏ p ∈ P, (1 + 1 / (p : ℚ))
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  keep : ∀ c p : ℕ, p ∈ P → c ∣ p + 1 → F.keep c = true
  seed : ∀ X : List ℕ, (∀ x ∈ X, x ∈ P) → X.Nodup → F.reject X (succProd X) = false
  led : ¬ 3 ^ (F.cap + 1) ∣ ∏ p ∈ P, (p + 1)
  hm : 512 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    unfold powMod
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem not_comp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : comp p = false := by
  have hfermat : ∀ b : ℕ, b.Prime → b ≠ p → b ^ (p - 1) % p = 1 % p := fun b hb hbp => by
    have hcop : Nat.Coprime b p := (Nat.coprime_primes hb hp).mpr hbp
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    exact h
  unfold comp
  rw [Bool.or_eq_false_iff]
  refine ⟨FrontierTrial.trial_prime hp, ?_⟩
  · rw [Bool.and_eq_false_iff]
    by_cases hlt : p < 2 ^ 64
    · right
      have hfuel : p - 1 < 256 ^ 8 := by
        norm_num at hlt ⊢
        omega
      rw [Bool.or_eq_false_iff, powMod_eq p 8 2 (p - 1) hfuel, hfermat 2 Nat.prime_two (Ne.symm hp2)]
      refine ⟨bne_self_eq_false' .., ?_⟩
      rw [Bool.and_eq_false_iff]
      by_cases h3 : 3 < p
      · right
        rw [powMod_eq p 8 3 (p - 1) hfuel, hfermat 3 Nat.prime_three (by omega)]
        exact bne_self_eq_false' ..
      · left
        by_contra hb
        rw [Bool.not_eq_false, Nat.blt_eq] at hb
        exact h3 hb
    · left
      by_contra hb
      rw [Bool.not_eq_false, Nat.blt_eq] at hb
      exact hlt hb

theorem minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold minOpt at h
    split at h <;> exact absurd h (by simp)

theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [minOpt] at h
  | v :: t, y, h => by
    unfold minOpt at h
    split at h
    · rename_i hn
      have ht := minOpt_none t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := minOpt_some t u hu
      rw [Option.some.injEq] at h
      subst h
      refine ⟨?_, fun w hw => ?_⟩
      · rcases Nat.le_total v u with hvu | huv
        · rw [Nat.min_eq_left hvu]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right huv]
          exact List.mem_cons_of_mem _ hut
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.min_le_left _ _
        · exact (Nat.min_le_right _ _).trans (hmin w hw)

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false) : dead X Y v = false ∧ v ≠ y := by
  unfold dead at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

theorem firstLive_some (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive X Y f l = some (y, r) →
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l
  | 0, _, _, _, h => by simp [firstLive] at h
  | f + 1, l, y, r, h => by
    unfold firstLive at h
    split at h
    · exact absurd h (by simp)
    · rename_i v hv
      obtain ⟨hvl, hvmin⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · obtain ⟨hy, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y f _ y r h
        have hne : ∀ w ∈ l, dead X Y w = false → (w != v) = true := fun w _ hwd => by
          rw [bne_iff_ne]
          rintro rfl
          rw [hd] at hwd
          exact absurd hwd (by simp)
        exact ⟨(List.mem_filter.mp hy).1, hyd,
          fun w hw hwd => hymin w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd,
          fun w hw hwd hwy => hrest w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd hwy,
          fun w hw => (List.mem_filter.mp (hsub w hw)).1⟩
      · rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hvl, by simpa using hd, fun w hw _ => hvmin w hw,
          fun w hw _ hwy => List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwy⟩,
          fun w hw => (List.mem_filter.mp hw).1⟩

theorem firstLive_none (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ), l.length < f → firstLive X Y f l = none →
    ∀ v ∈ l, dead X Y v = true
  | 0, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, l, hf, h => by
    unfold firstLive at h
    split at h
    · rename_i hn
      rw [minOpt_none l hn]
      intro v hv
      exact absurd hv List.not_mem_nil
    · rename_i v hv
      obtain ⟨hvl, -⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · have hlen : (l.filter (fun u => u != v)).length < l.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨v, hvl, by simp⟩
        have ih := firstLive_none X Y f _ (by omega) h
        intro w hw
        by_cases hwv : w = v
        · rw [hwv]
          exact hd
        · exact ih w (List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwv⟩)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : F.keep c = true)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h61, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => F.keep c && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (F.keep c && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ (F.cap + 1) ∣ 3 ^ a * s) : 3 ^ (F.cap + 1) ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.

theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) : p ∈ cands X N ∧ dead X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (C.keep c p hp hcp) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < F.cap + 1 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : F.cap + 1 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < 3 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hmem : d ∈ subProdsLe (N / 3 ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hled : ¬ 3 ^ (F.cap + 1) ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [bne_iff_ne]
    exact fun h0 => hled (Nat.dvd_of_mod_eq_zero h0)
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands X N, dead X Y v = false → N' ≤ v) :
    St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 243 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact (not_lt_of_ge E) key

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 512 + 1) * 17169973579350260 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 512 * 17099604835172352 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 512) * (17169973579350260 / 17099604835172352) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 512) * (17169973579350260 / 17099604835172352) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 512 + 1) * 17169973579350260 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 512 * 17099604835172352 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

set_option maxRecDepth 8192 in
theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  change (2 ^ 512 + 1) * 17169973579350260 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
    2 * 2 ^ 512 * 17099604835172352 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3) at hnum
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (C.keep _ q hqP (hg q).1)
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ (F.cap + 1) ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    apply le_remaining _ hledB
    by_contra hbad
    exact hledB ((pow_dvd_pow 3 (Nat.succ_le_of_lt (Nat.lt_of_not_ge hbad))).trans (dvd_mul_right _ _))
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := C.lower
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 512 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (17169973579350260 / 17099604835172352) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 512) * (17169973579350260 / 17099604835172352) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (17169973579350260 / 17099604835172352) ≤ (1 + 1 / (2 : ℚ) ^ 512) * (17169973579350260 / 17099604835172352) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (17169973579350260 / 17099604835172352) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 512) * (17169973579350260 / 17099604835172352) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 6. The search, run by the kernel.

end OMA.FiveLargeRootFrontier

namespace OMA.FiveLargeRootFrontier

/-- A finite index of values refuted once by the compositeness test. -/
inductive CompositeIndex where
  | empty
  | node (key : ℕ) (lower higher : CompositeIndex)

def CompositeIndex.lookup (value : ℕ) : CompositeIndex → Bool
  | .empty => false
  | .node key lower higher =>
      if value == key then true
      else if Nat.blt value key then lower.lookup value else higher.lookup value

def CompositeIndex.valid : CompositeIndex → Bool
  | .empty => true
  | .node key lower higher => comp key && lower.valid && higher.valid

theorem CompositeIndex.lookup_sound {index : CompositeIndex} (verified : index.valid = true)
    {value : ℕ} (found : index.lookup value = true) : comp value = true := by
  induction index with
  | empty => simp [CompositeIndex.lookup] at found
  | node key lower higher left right =>
    simp only [CompositeIndex.valid,Bool.and_eq_true] at verified
    simp only [CompositeIndex.lookup] at found
    split at found
    next equal =>
      have e := beq_iff_eq.mp equal
      exact e ▸ verified.1.1
    next =>
      split at found
      · exact left verified.1.2 found
      · exact right verified.2 found

def deadMemo (index : CompositeIndex) (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || (FrontierTrial.trial v || index.lookup v) || memB v X || memB v Y

theorem deadMemo_sound {index : CompositeIndex} (ok : index.valid = true) {X Y : List ℕ}
    {v : ℕ} (stop : deadMemo index X Y v = true) : dead X Y v = true := by
  simp only [deadMemo,dead,Bool.or_eq_true] at stop ⊢
  rcases stop with (((zero|check)|known)|excluded)
  · exact Or.inl (Or.inl (Or.inl zero))
  · refine Or.inl (Or.inl (Or.inr ?_))
    rcases check with trial|memo
    · unfold comp
      simp [trial]
    · exact CompositeIndex.lookup_sound ok memo
  · exact Or.inl (Or.inr known)
  · exact Or.inr excluded

end OMA.FiveLargeRootFrontier

namespace OMA.FiveLargeRootFrontier

variable [K : Cfg]

/-- In each window a child treats its prime as the least support member missing
from the prefix. The empty-window branch keeps the prefix and moves the floor. -/
def memoMulti (index : CompositeIndex) (holes : List (List ℕ × ℕ)) (Y need : List ℕ) :
    ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | f + 1, X, N, O, S, Pi =>
    (need.any (fun q => decide (q < N ∧ q ∉ X))) || K.reject X S || upOkA Pi S || lowOkA O S Pi N ||
      holes.any (fun h => h.1 == X && h.2 == N) ||
      ((candsA O S N).all (fun q =>
        deadMemo index X Y q || lowOkA O S Pi q ||
          memoMulti index holes Y need f (q :: X) (q+1) (opensCons q X O) ((q+1)*S) (q*Pi)) &&
        memoMulti index holes Y need f X (2*N-1) O S Pi)

theorem memoMulti_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (index : CompositeIndex) (ok : index.valid = true)
    (holes : List (List ℕ × ℕ)) (Y need : List ℕ)
    (req : ∀ q ∈ need, q ∈ P)
    (hh : ∀ X N, (X,N) ∈ holes → St P X Y N → False) :
    ∀ f X N O S Pi, O = opens X → S = succProd X → Pi = X.prod →
      memoMulti index holes Y need f X N O S Pi = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, chk, _ => by simp [memoMulti] at chk
  | f+1, X, N, O, S, Pi, hO, hS, hPi, chk, h => by
    classical
    subst hO hS hPi
    unfold memoMulti at chk
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at chk
    rcases chk with ((((miss|hf)|hu)|hl)|hhole)|both
    · rw [List.any_eq_true] at miss
      obtain ⟨q, hq, hbad⟩ := miss
      have impossible := of_decide_eq_true hbad
      exact impossible.2 (h.2.2.2 q (req q hq) impossible.1)
    · exact Bool.noConfusion ((C.seed X h.1 h.2.1).symm.trans hf)
    · exact up_kill C h hu
    · exact low_kill C h hl
    · rw [List.any_eq_true] at hhole
      obtain ⟨⟨x,n⟩, hm, he⟩ := hhole
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact hh _ _ hm h
    rw [Bool.and_eq_true] at both
    by_cases noMissing : ∀ p ∈ P, p < 2*N-1 → p ∈ X
    · exact memoMulti_sound C index ok holes Y need req hh f X (2*N-1) _ _ _ rfl rfl rfl both.2
        ⟨h.1,h.2.1,h.2.2.1,noMissing⟩
    push Not at noMissing
    obtain ⟨w,hwP,hwLess,hwX⟩ := noMissing
    have existsMissing : ∃ q : ℕ, q ∈ P ∧ q ∉ X := ⟨w,hwP,hwX⟩
    let q := Nat.find existsMissing
    have spec : q ∈ P ∧ q ∉ X := Nat.find_spec existsMissing
    have minimal : ∀ p ∈ P, p ∉ X → q ≤ p := fun p hp hx =>
      Nat.find_min' existsMissing (show p ∈ P ∧ p ∉ X from ⟨hp,hx⟩)
    have hqFloor : ¬ q < N := fun lt => spec.2 (h.2.2.2 _ spec.1 lt)
    have hqw := minimal w hwP hwX
    have hqSt : St P X Y q := by
      refine ⟨h.1,h.2.1,h.2.2.1,fun p hp hlt => ?_⟩
      by_contra hn
      exact (Nat.not_le_of_lt hlt) (minimal p hp hn)
    obtain ⟨mCand,live⟩ := cand_mem C h spec.1 hqFloor (by omega) spec.2
    have hcase := List.all_eq_true.mp both.1 q mCand
    rw [Bool.or_eq_true, Bool.or_eq_true] at hcase
    rcases hcase with (no|low)|next
    · exact Bool.noConfusion (live.symm.trans (deadMemo_sound ok no))
    · exact low_kill C hqSt low
    · have hi := incl hqSt spec.1 spec.2
      refine memoMulti_sound C index ok holes Y need req hh f (q::X) (q+1) _ _ _ (opens_cons q X).symm
        rfl rfl next ⟨hi.1,hi.2.1,hi.2.2.1,fun p hp hlt => ?_⟩
      by_cases he : p=q
      · simp [he]
      · exact List.mem_cons_of_mem _ (hqSt.2.2.2 p hp (by omega))

theorem memoMulti_chunk {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (index : CompositeIndex) (ok : index.valid = true)
    (holes : List (List ℕ × ℕ)) (Y need : List ℕ)
    (req : ∀ q ∈ need, q ∈ P)
    (hh : ∀ X N, (X,N) ∈ holes → St P X Y N → False)
    (f : ℕ) (X : List ℕ) (N : ℕ)
    (chk : memoMulti index holes Y need f X N (opens X) (succProd X) X.prod = true) : St P X Y N → False :=
  memoMulti_sound C index ok holes Y need req hh f X N _ _ _ rfl rfl rfl chk

end OMA.FiveLargeRootFrontier

namespace ZeroBudgetRoot
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

theorem ordinary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (he : n.factorization 3=5) :
    let P := (n.primeFactors.erase 2).erase 3
    (∀ p ∈ P, p.Prime ∧ p≠2) ∧ 3∉P ∧
    (∀ q : ℕ, q.Prime → q≠2 → q≠3 → (q∈P ↔ q∣n)) ∧
    (2^(padicValNat 2 n)+1)*(1+3^5)*(∏ p∈P,(p+1)) =
      2^(padicValNat 2 n+1)*3^5*(∏ p∈P,p) := by
  have hn0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr h2 h3
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬2≤n.factorization r := fun hh =>
      h3 ((hu r).mp ⟨pr,h2,(pr.pow_dvd_iff_le_factorization hn0).mpr hh⟩)
    omega
  have h3 : 3∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),hn0⟩
  obtain ⟨hp,E⟩ := kernel_balance_one hn h3 (by decide) hs
  rw [he,Nat.factorization_def n Nat.prime_two] at E
  have eq : (n.primeFactors.erase 2).filter (fun r => r∉({3}:Finset ℕ)) =
      (n.primeFactors.erase 2).erase 3 := by ext p; simp [and_comm]
  rw [eq] at hp E
  refine ⟨hp, Finset.notMem_erase _ _, ?_, E⟩
  intro q hq q2 q3
  simp [Nat.mem_primeFactors,hq,hn0,q2,q3]

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

set_option maxHeartbeats 1500000 in
theorem frontier {a R : ℕ} {P : Finset ℕ} (hp : ∀ p∈P, p.Prime ∧ p≠2)
    (h3 : 3∉P) (hr : R∈P) (large : 2^46≤R) (modR : R%3=2)
    (bin : R∣2^a+1)
    (E : (2^a+1)*(1+3^5)*(∏ p∈P,(p+1))=2^(a+1)*3^5*(∏p∈P,p)) :
    let T := P.erase R
    (∀p∈T,p.Prime ∧ p≠2) ∧ 3∉T ∧
    (2^a+1)*244*(∏p∈T,(p+1)) ≤ 2^(a+1)*243*(∏p∈T,p) ∧
    (2 : ℚ) ≤ (1+1/(2:ℚ)^a)*(244*(2^46+1)/(243*(2:ℚ)^46))*(∏p∈T,(1+1/(p:ℚ))) ∧
    (¬3^5 ∣ ∏p∈T,(p+1)) ∧
    (∀ c, c.Prime → c≠2 → c≠3 → ∀ p∈T, c∣p+1 → c∈T) ∧
    (∀ c, c.Prime → c≠2 → c≠3 → ∀p∈T, ∀q∈T, c∣p+1 → c∣q+1 → p=q) ∧
    (∀ c, c.Prime → c≠2 → c≠3 → ∀p∈T, ¬c*c∣p+1) ∧
    (∀p∈T,¬61∣p+1) := by
  let T := P.erase R
  have sub : T ⊆ P := Finset.erase_subset _ _
  have hpT (p : ℕ) (h : p∈T) := hp p (sub h)
  have pos : 0<R := by omega
  have n3 : ∀ {p : ℕ}, p≠3 → p∉({3}:Finset ℕ) := fun h eq => h (Finset.mem_singleton.mp eq)
  obtain ⟨s1,_,s3,binfree,_,s6,_,kernelFree⟩ := facts hp (prime_dvd_prime_pow (e:=5) Nat.prime_three) E
  have free := binfree R (hp R hr).1 (hp R hr).2 (n3 (fun h => h3 (h ▸ hr))) bin
  have eq : (R+1)*((2^a+1)*244*(∏p∈T,(p+1))) = R*(2^(a+1)*243*(∏p∈T,p)) := by
    have e := E
    rw [←Finset.mul_prod_erase P (fun p : ℕ => p+1) hr, ←Finset.mul_prod_erase P (fun p : ℕ => p) hr] at e
    change (2^a+1)*244*((R+1)*(∏p∈T,(p+1))) = 2^(a+1)*243*(R*(∏p∈T,p)) at e
    linear_combination e
  have lower : (2^a+1)*244*(∏p∈T,(p+1)) ≤ 2^(a+1)*243*(∏p∈T,p) := by
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ ≤ (R+1)*((2^a+1)*244*(∏p∈T,(p+1))) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := eq
  refine ⟨hpT,fun h => h3 (sub h),lower,?_,?_,?_,?_,?_,?_⟩
  · have er : ((R:ℚ)+1)*(((2:ℚ)^a+1)*244*(∏p∈T,((p:ℚ)+1))) =
        R*((2:ℚ)^(a+1)*243*(∏p∈T,(p:ℚ))) := by
      have cast := congrArg (Nat.cast : ℕ → ℚ) eq
      push_cast at cast
      exact cast
    have pp : 0 < ∏p∈T,(p:ℚ) := Finset.prod_pos fun p h => by exact_mod_cast (hpT p h).1.pos
    have wt : (∏p∈T,(1+1/(p:ℚ))) = (∏p∈T,((p:ℚ)+1))/(∏p∈T,(p:ℚ)) := by
      rw [←Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p h
      have : (0:ℚ)<p := by exact_mod_cast (hpT p h).1.pos
      field_simp
    have rpos : (0:ℚ)<R := by exact_mod_cast pos
    have pe : (2:ℚ) = (1+1/(2:ℚ)^a)*(244/243)*(((R:ℚ)+1)/R)*(∏p∈T,(1+1/(p:ℚ))) := by
      rw [wt]
      rw [pow_succ] at er
      field_simp
      linarith
    have LR : (2:ℚ)^46 ≤ R := by exact_mod_cast (show 2^46≤R by omega)
    have cap : ((R:ℚ)+1)/R ≤ ((2:ℚ)^46+1)/2^46 :=
      (div_le_div_iff₀ rpos (by norm_num)).mpr (by nlinarith only [LR])
    have a0 : 0 ≤ 1+1/(2:ℚ)^a := by positivity
    have t0 : 0 ≤ ∏p∈T,(1+1/(p:ℚ)) := Finset.prod_nonneg fun p h => by positivity
    calc
      _ = _ := pe
      _ ≤ (1+1/(2:ℚ)^a)*(244/243)*(((2:ℚ)^46+1)/2^46)*(∏p∈T,(1+1/(p:ℚ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap (mul_nonneg a0 (by norm_num))) t0
      _ = _ := by ring
  · intro hT
    have next : 3∣R+1 := by omega
    have budget : 3^6 ∣ ∏p∈P,(p+1) := by
      rw [←Finset.mul_prod_erase P (fun p : ℕ => p+1) hr]
      have hd : (3:ℕ)*3^5 ∣ (R+1)*(∏p∈T,(p+1)) := Nat.mul_dvd_mul next hT
      exact hd
    have rhs := (Dvd.dvd.mul_left budget ((2^a+1)*(1+3^5)))
    rw [E] at rhs
    have exp : 3^5*3 ∣ 3^5*(2^(a+1)*∏p∈P,p) := by
      rw [show 3^5*(2^(a+1)*∏p∈P,p)=2^(a+1)*3^5*(∏p∈P,p) by ring]
      exact rhs
    have d := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3^5) exp
    rcases Nat.prime_three.dvd_mul.mp d with h | h
    · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h)
    · obtain ⟨q,hm,hd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h
      exact h3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp q hm).1).mp hd) ▸ hm)
  · intro c hc h2 hc3 p hh hd
    apply Finset.mem_erase.mpr
    refine ⟨?_, s1 c hc h2 (n3 hc3) p (sub hh) hd⟩
    rintro rfl
    exact free p (sub hh) hd
  · exact fun c hc h2 h3' p hh q hq => s3 c hc h2 (n3 h3') p (sub hh) q (sub hq)
  · exact fun c hc h2 h3' p hh => s6 c hc h2 (n3 h3') p (sub hh)
  · exact fun p hh => kernelFree 61 (by decide) (by decide) (by decide) (by decide) p (sub hh)

end ZeroBudgetRoot


namespace OMA.FiveLargeRootFrontier

def verifiedComposites : CompositeIndex :=
  .node 802144807
    (.node 31092223
      (.node 2549221
        (.node 418567
          (.node 113401
            (.node 50887
              (.node 26623
                (.node 13303
                  (.node 10921
                    (.node 3551
                      (.empty)
                      (.empty))
                    (.node 12191
                      (.empty)
                      (.empty)))
                  (.node 24511
                    (.node 17617
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 35143
                  (.node 32761
                    (.node 28381
                      (.empty)
                      (.empty))
                    (.node 33017
                      (.empty)
                      (.empty)))
                  (.node 48703
                    (.node 47071
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 101767
                (.node 78943
                  (.node 70591
                    (.node 54463
                      (.empty)
                      (.empty))
                    (.node 75043
                      (.empty)
                      (.empty)))
                  (.node 100423
                    (.node 88063
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 105463
                  (.node 104641
                    (.node 101791
                      (.empty)
                      (.empty))
                    (.node 104647
                      (.empty)
                      (.empty)))
                  (.node 108853
                    (.node 107017
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 214327
              (.node 163201
                (.node 146371
                  (.node 131407
                    (.node 121801
                      (.empty)
                      (.empty))
                    (.node 141727
                      (.empty)
                      (.empty)))
                  (.node 152587
                    (.node 150361
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 195583
                  (.node 186943
                    (.node 182557
                      (.empty)
                      (.empty))
                    (.node 194563
                      (.empty)
                      (.empty)))
                  (.node 196093
                    (.node 195847
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 315871
                (.node 304783
                  (.node 286207
                    (.node 242917
                      (.empty)
                      (.empty))
                    (.node 292651
                      (.empty)
                      (.empty)))
                  (.node 305317
                    (.node 304921
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 391927
                  (.node 350611
                    (.node 315901
                      (.empty)
                      (.empty))
                    (.node 389821
                      (.empty)
                      (.empty)))
                  (.node 401767
                    (.node 392191
                      (.empty)
                      (.empty))
                    (.empty))))))
          (.node 1221271
            (.node 836167
              (.node 610663
                (.node 526333
                  (.node 427543
                    (.node 424321
                      (.empty)
                      (.empty))
                    (.node 450733
                      (.empty)
                      (.empty)))
                  (.node 566221
                    (.node 526663
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 757573
                  (.node 652807
                    (.node 636583
                      (.empty)
                      (.empty))
                    (.node 730231
                      (.empty)
                      (.empty)))
                  (.node 814441
                    (.node 808141
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 975607
                (.node 971647
                  (.node 907261
                    (.node 859063
                      (.empty)
                      (.empty))
                    (.node 971623
                      (.empty)
                      (.empty)))
                  (.node 975487
                    (.node 971743
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 1133617
                  (.node 1123753
                    (.node 1052383
                      (.empty)
                      (.empty))
                    (.node 1127551
                      (.empty)
                      (.empty)))
                  (.node 1202911
                    (.node 1195903
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 1948831
              (.node 1509103
                (.node 1253743
                  (.node 1252981
                    (.node 1221343
                      (.empty)
                      (.empty))
                    (.node 1253233
                      (.empty)
                      (.empty)))
                  (.node 1501183
                    (.node 1398013
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 1628287
                  (.node 1566973
                    (.node 1559287
                      (.empty)
                      (.empty))
                    (.node 1567231
                      (.empty)
                      (.empty)))
                  (.node 1710481
                    (.node 1703623
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 2264887
                (.node 2104831
                  (.node 2080513
                    (.node 2017207
                      (.empty)
                      (.empty))
                    (.node 2096767
                      (.empty)
                      (.empty)))
                  (.node 2240383
                    (.node 2108023
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 2442751
                  (.node 2289631
                    (.node 2289241
                      (.empty)
                      (.empty))
                    (.node 2405503
                      (.empty)
                      (.empty)))
                  (.node 2546023
                    (.node 2505211
                      (.empty)
                      (.empty))
                    (.empty)))))))
        (.node 12534751
          (.node 5092201
            (.node 3429247
              (.node 3133951
                (.node 3014623
                  (.node 2786263
                    (.node 2607463
                      (.empty)
                      (.empty))
                    (.node 3006463
                      (.empty)
                      (.empty)))
                  (.node 3133693
                    (.node 3133687
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 3348607
                  (.node 3231133
                    (.node 3213823
                      (.empty)
                      (.empty))
                    (.node 3257767
                      (.empty)
                      (.empty)))
                  (.node 3421183
                    (.node 3413551
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 4160773
                (.node 4034431
                  (.node 3628861
                    (.node 3574663
                      (.empty)
                      (.empty))
                    (.node 3871561
                      (.empty)
                      (.empty)))
                  (.node 4039933
                    (.node 4039201
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 4878751
                  (.node 4575223
                    (.node 4210903
                      (.empty)
                      (.empty))
                    (.node 4783543
                      (.empty)
                      (.empty)))
                  (.node 4885471
                    (.node 4885087
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 7795327
              (.node 6428287
                (.node 6029311
                  (.node 5572381
                    (.node 5222983
                      (.empty)
                      (.empty))
                    (.node 6028207
                      (.empty)
                      (.empty)))
                  (.node 6238207
                    (.node 6237151
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 7255543
                  (.node 6513151
                    (.node 6464791
                      (.empty)
                      (.empty))
                    (.node 6814903
                      (.empty)
                      (.empty)))
                  (.node 7773823
                    (.node 7773151
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 9757567
                (.node 9213901
                  (.node 9069901
                    (.node 8387551
                      (.empty)
                      (.empty))
                    (.node 9156991
                      (.empty)
                      (.empty)))
                  (.node 9604603
                    (.node 9566503
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 12057151
                  (.node 10444087
                    (.node 10184407
                      (.empty)
                      (.empty))
                    (.node 12023653
                      (.empty)
                      (.empty)))
                  (.node 12534733
                    (.node 12072097
                      (.empty)
                      (.empty))
                    (.empty))))))
          (.node 19541887
            (.node 16156807
              (.node 13832383
                (.node 13575607
                  (.node 12927073
                    (.node 12548611
                      (.empty)
                      (.empty))
                    (.node 13497943
                      (.empty)
                      (.empty)))
                  (.node 13716991
                    (.node 13631461
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 14511103
                  (.node 14297341
                    (.node 13942633
                      (.empty)
                      (.empty))
                    (.node 14396203
                      (.empty)
                      (.empty)))
                  (.node 16137727
                    (.node 15545983
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 18722887
                (.node 16775071
                  (.node 16202623
                    (.node 16200823
                      (.empty)
                      (.empty))
                    (.node 16646143
                      (.empty)
                      (.empty)))
                  (.node 16777087
                    (.node 16775167
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 19254127
                  (.node 19246321
                    (.node 18732211
                      (.empty)
                      (.empty))
                    (.node 19246333
                      (.empty)
                      (.empty)))
                  (.node 19541503
                    (.node 19540351
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 26058751
              (.node 22436221
                (.node 20369023
                  (.node 20217853
                    (.node 20047711
                      (.empty)
                      (.empty))
                    (.node 20368807
                      (.empty)
                      (.empty)))
                  (.node 20890921
                    (.node 20888191
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 25069567
                  (.node 24948733
                    (.node 24112831
                      (.empty)
                      (.empty))
                    (.node 25068541
                      (.empty)
                      (.empty)))
                  (.node 25854151
                    (.node 25713151
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 27262897
                (.node 27152407
                  (.node 26968063
                    (.node 26076097
                      (.empty)
                      (.empty))
                    (.node 27000703
                      (.empty)
                      (.empty)))
                  (.node 27259621
                    (.node 27259543
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 27885271
                  (.node 27666607
                    (.node 27431647
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 30974623
                    (.node 30972511
                      (.empty)
                      (.empty))
                    (.empty))))))))
      (.node 167119327
        (.node 73610791
          (.node 47825143
            (.node 38494207
              (.node 36627967
                (.node 33550207
                  (.node 31215607
                    (.node 31096831
                      (.empty)
                      (.empty))
                    (.node 33288223
                      (.empty)
                      (.empty)))
                  (.node 36627901
                    (.node 33677311
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 38470051
                  (.node 36634111
                    (.node 36630151
                      (.empty)
                      (.empty))
                    (.node 38420167
                      (.empty)
                      (.empty)))
                  (.node 38492647
                    (.node 38488063
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 40737943
                (.node 40414393
                  (.node 38797237
                    (.node 38792353
                      (.empty)
                      (.empty))
                    (.node 40083391
                      (.empty)
                      (.empty)))
                  (.node 40435711
                    (.node 40428307
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 44872447
                  (.node 41779831
                    (.node 40787941
                      (.empty)
                      (.empty))
                    (.node 44736511
                      (.empty)
                      (.empty)))
                  (.node 46360333
                    (.node 45088423
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 53576671
              (.node 49897213
                (.node 48234127
                  (.node 48192901
                    (.node 48103423
                      (.empty)
                      (.empty))
                    (.node 48195841
                      (.empty)
                      (.empty)))
                  (.node 49808383
                    (.node 48288391
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 51423871
                  (.node 50143231
                    (.node 50139007
                      (.empty)
                      (.empty))
                    (.node 50200063
                      (.empty)
                      (.empty)))
                  (.node 52124287
                    (.node 52114423
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 64550911
                (.node 62187007
                  (.node 55326223
                    (.node 53576701
                      (.empty)
                      (.empty))
                    (.node 62185471
                      (.empty)
                      (.empty)))
                  (.node 62431231
                    (.node 62193247
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 72551551
                  (.node 67096573
                    (.node 66576193
                      (.empty)
                      (.empty))
                    (.node 72163327
                      (.empty)
                      (.empty)))
                  (.node 73260217
                    (.node 72559231
                      (.empty)
                      (.empty))
                    (.empty))))))
          (.node 104248831
            (.node 83769877
              (.node 77480503
                (.node 76975543
                  (.node 76545463
                    (.node 74850361
                      (.empty)
                      (.empty))
                    (.node 76545901
                      (.empty)
                      (.empty)))
                  (.node 77016487
                    (.node 76986367
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 80790727
                  (.node 77621503
                    (.node 77594623
                      (.empty)
                      (.empty))
                    (.node 78061567
                      (.empty)
                      (.empty)))
                  (.node 81475783
                    (.node 81475231
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 96951853
                (.node 96456847
                  (.node 89456767
                    (.node 89146501
                      (.empty)
                      (.empty))
                    (.node 90166441
                      (.empty)
                      (.empty)))
                  (.node 96468991
                    (.node 96468247
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 100277887
                  (.node 97062463
                    (.node 96963343
                      (.empty)
                      (.empty))
                    (.node 100274221
                      (.empty)
                      (.empty)))
                  (.node 103453183
                    (.node 100401151
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 134216671
              (.node 123896053
                (.node 115177291
                  (.node 110592721
                    (.node 109471231
                      (.empty)
                      (.empty))
                    (.node 114220291
                      (.empty)
                      (.empty)))
                  (.node 123890047
                    (.node 116088757
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 125581711
                  (.node 124847221
                    (.node 124387327
                      (.empty)
                      (.empty))
                    (.node 125574373
                      (.empty)
                      (.empty)))
                  (.node 134193151
                    (.node 133168897
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 153972703
                (.node 145092097
                  (.node 144326563
                    (.node 134709247
                      (.empty)
                      (.empty))
                    (.node 144326647
                      (.empty)
                      (.empty)))
                  (.node 153951103
                    (.node 153941653
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 160333567
                  (.node 155188951
                    (.node 155188063
                      (.empty)
                      (.empty))
                    (.node 156121087
                      (.empty)
                      (.empty)))
                  (.node 162951541
                    (.node 161644543
                      (.empty)
                      (.empty))
                    (.empty)))))))
        (.node 413743933
          (.node 290206141
            (.node 215744383
              (.node 192389473
                (.node 186805951
                  (.node 178945783
                    (.node 178305703
                      (.empty)
                      (.empty))
                    (.node 180332023
                      (.empty)
                      (.empty)))
                  (.node 191430583
                    (.node 186901471
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 200572927
                  (.node 200536201
                    (.node 192936511
                      (.empty)
                      (.empty))
                    (.node 200556541
                      (.empty)
                      (.empty)))
                  (.node 209790463
                    (.node 208497151
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 259213183
                (.node 247779967
                  (.node 218076871
                    (.node 218063863
                      (.empty)
                      (.empty))
                    (.node 221182501
                      (.empty)
                      (.empty)))
                  (.node 249724927
                    (.node 248741887
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 269828023
                  (.node 269779063
                    (.node 266337541
                      (.empty)
                      (.empty))
                    (.node 269825341
                      (.empty)
                      (.empty)))
                  (.node 288653311
                    (.node 270270463
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 360710143
              (.node 312240127
                (.node 307953661
                  (.node 306182143
                    (.node 299714647
                      (.empty)
                      (.empty))
                    (.node 307328641
                      (.empty)
                      (.empty)))
                  (.node 308066047
                    (.node 308065951
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 334238623
                  (.node 326303743
                    (.node 312664063
                      (.empty)
                      (.empty))
                    (.node 333754207
                      (.empty)
                      (.empty)))
                  (.node 357892063
                    (.node 334246903
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 398934463
                (.node 385827391
                  (.node 385805311
                    (.node 370882417
                      (.empty)
                      (.empty))
                    (.node 385826647
                      (.empty)
                      (.empty)))
                  (.node 385875967
                    (.node 385872931
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 401604607
                  (.node 401111551
                    (.node 401096671
                      (.empty)
                      (.empty))
                    (.node 401145343
                      (.empty)
                      (.empty)))
                  (.node 411390943
                    (.node 411336703
                      (.empty)
                      (.empty))
                    (.empty))))))
          (.node 615508573
            (.node 495496237
              (.node 436127743
                (.node 420066001
                  (.node 417189217
                    (.node 416841727
                      (.empty)
                      (.empty))
                    (.node 417217153
                      (.empty)
                      (.empty)))
                  (.node 432012487
                    (.node 431980543
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 446164351
                  (.node 438298813
                    (.node 436934143
                      (.empty)
                      (.empty))
                    (.node 438466183
                      (.empty)
                      (.empty)))
                  (.node 464694751
                    (.node 464350591
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 536870911
                (.node 518488063
                  (.node 517017847
                    (.node 499371391
                      (.empty)
                      (.empty))
                    (.node 517067743
                      (.empty)
                      (.empty)))
                  (.node 536803327
                    (.node 518520823
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 577200913
                  (.node 539655847
                    (.node 538993561
                      (.empty)
                      (.empty))
                    (.node 573525247
                      (.empty)
                      (.empty)))
                  (.node 614610943
                    (.node 577306591
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 668421601
              (.node 624480223
                (.node 620258887
                  (.node 615809023
                    (.node 615520831
                      (.empty)
                      (.empty))
                    (.node 615841663
                      (.empty)
                      (.empty)))
                  (.node 623862571
                    (.node 621012541
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 641334271
                  (.node 624492541
                    (.node 624484351
                      (.empty)
                      (.empty))
                    (.node 625340413
                      (.empty)
                      (.empty)))
                  (.node 652600831
                    (.node 651806167
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 769560823
                (.node 747605503
                  (.node 721414783
                    (.node 713172013
                      (.empty)
                      (.empty))
                    (.node 721418911
                      (.empty)
                      (.empty)))
                  (.node 768604741
                    (.node 747605941
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 771133471
                  (.node 769654783
                    (.node 769652581
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 771227647
                    (.node 771227551
                      (.empty)
                      (.empty))
                    (.empty)))))))))
    (.node 13958643583
      (.node 3489654061
        (.node 1714454527
          (.node 1172307967
            (.node 994992127
              (.node 864026623
                (.node 822781951
                  (.node 803111167
                    (.node 802225663
                      (.empty)
                      (.empty))
                    (.node 803207683
                      (.empty)
                      (.empty)))
                  (.node 864024151
                    (.node 834434311
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 872415223
                  (.node 868864141
                    (.node 868838911
                      (.empty)
                      (.empty))
                    (.node 872307487
                      (.empty)
                      (.empty)))
                  (.node 957111817
                    (.node 877718791
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 1079301367
                (.node 1073545183
                  (.node 1034035711
                    (.node 1004594893
                      (.empty)
                      (.empty))
                    (.node 1036148863
                      (.empty)
                      (.empty)))
                  (.node 1077665761
                    (.node 1073733631
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 1160824831
                  (.node 1149906943
                    (.node 1081065463
                      (.empty)
                      (.empty))
                    (.node 1154613247
                      (.empty)
                      (.empty)))
                  (.node 1172307943
                    (.node 1172092927
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 1543306591
              (.node 1250680831
                (.node 1242025087
                  (.node 1231805257
                    (.node 1224727423
                      (.empty)
                      (.empty))
                    (.node 1241511541
                      (.empty)
                      (.empty)))
                  (.node 1250582503
                    (.node 1248960511
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 1539121663
                  (.node 1293156223
                    (.node 1255162297
                      (.empty)
                      (.empty))
                    (.node 1536930943
                      (.empty)
                      (.empty)))
                  (.node 1542267007
                    (.node 1542258181
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 1645345783
                (.node 1604571181
                  (.node 1596981247
                    (.node 1543491967
                      (.empty)
                      (.empty))
                    (.node 1604386813
                      (.empty)
                      (.empty)))
                  (.node 1606216207
                    (.node 1606124287
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 1667694583
                  (.node 1645641721
                    (.node 1645373161
                      (.empty)
                      (.empty))
                    (.node 1667694463
                      (.empty)
                      (.empty)))
                  (.node 1714454263
                    (.node 1714140601
                      (.empty)
                      (.empty))
                    (.empty))))))
          (.node 2587885567
            (.node 2155347967
              (.node 1858779007
                (.node 1751220223
                  (.node 1737677791
                    (.node 1728049951
                      (.empty)
                      (.empty))
                    (.node 1744830463
                      (.empty)
                      (.empty)))
                  (.node 1857402103
                    (.node 1770661807
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 2130702367
                  (.node 1989885943
                    (.node 1982135293
                      (.empty)
                      (.empty))
                    (.node 2056481527
                      (.empty)
                      (.empty)))
                  (.node 2147213311
                    (.node 2147090431
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 2462785063
                (.node 2303379703
                  (.node 2299790431
                    (.node 2158602751
                      (.empty)
                      (.empty))
                    (.node 2301632383
                      (.empty)
                      (.empty)))
                  (.node 2449025023
                    (.node 2379027631
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 2497512781
                  (.node 2463529213
                    (.node 2463529183
                      (.empty)
                      (.empty))
                    (.node 2483008357
                      (.empty)
                      (.empty)))
                  (.node 2587885303
                    (.node 2567667457
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 3204038743
              (.node 2885152681
                (.node 2674041343
                  (.node 2610429823
                    (.node 2610402943
                      (.empty)
                      (.empty))
                    (.node 2670033661
                      (.empty)
                      (.empty)))
                  (.node 2863136383
                    (.node 2848942303
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 3084887053
                  (.node 3078594913
                    (.node 2885675647
                      (.empty)
                      (.empty))
                    (.node 3084345727
                      (.empty)
                      (.empty)))
                  (.node 3086613247
                    (.node 3084910207
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 3356647423
                (.node 3290691583
                  (.node 3212432407
                    (.node 3212215813
                      (.empty)
                      (.empty))
                    (.node 3290680801
                      (.empty)
                      (.empty)))
                  (.node 3337724671
                    (.node 3290882047
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 3456096607
                  (.node 3428907007
                    (.node 3360940333
                      (.empty)
                      (.empty))
                    (.node 3455473663
                      (.empty)
                      (.empty)))
                  (.node 3489229951
                    (.node 3489021847
                      (.empty)
                      (.empty))
                    (.empty)))))))
        (.node 7021750303
          (.node 4966046167
            (.node 4295811313
              (.node 3964270591
                (.node 3566927863
                  (.node 3506390527
                    (.node 3495471127
                      (.empty)
                      (.empty))
                    (.node 3541324351
                      (.empty)
                      (.empty)))
                  (.node 3963943537
                    (.node 3716129503
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 4294443007
                  (.node 3980263423
                    (.node 3964479487
                      (.empty)
                      (.empty))
                    (.node 4294436863
                      (.empty)
                      (.empty)))
                  (.node 4294967293
                    (.node 4294959103
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 4917562423
                (.node 4752998113
                  (.node 4317246697
                    (.node 4316421127
                      (.empty)
                      (.empty))
                    (.node 4643790847
                      (.empty)
                      (.empty)))
                  (.node 4898914303
                    (.node 4898422783
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 4927059967
                  (.node 4927058431
                    (.node 4926439423
                      (.empty)
                      (.empty))
                    (.node 4927058911
                      (.empty)
                      (.empty)))
                  (.node 4965430783
                    (.node 4927258591
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 6425655343
              (.node 5771350951
                (.node 5175770623
                  (.node 5001807301
                    (.node 4968100351
                      (.empty)
                      (.empty))
                    (.node 5172624823
                      (.empty)
                      (.empty)))
                  (.node 5697884581
                    (.node 5347817983
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 6417547231
                  (.node 6173968291
                    (.node 6173967871
                      (.empty)
                      (.empty))
                    (.node 6174015487
                      (.empty)
                      (.empty)))
                  (.node 6418321453
                    (.node 6417743743
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 6721880653
                (.node 6582255583
                  (.node 6581492647
                    (.node 6425673343
                      (.empty)
                      (.empty))
                    (.node 6582255103
                      (.empty)
                      (.empty)))
                  (.node 6713206783
                    (.node 6670703581
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 6979268503
                  (.node 6911688703
                    (.node 6857817853
                      (.empty)
                      (.empty))
                    (.node 6950711101
                      (.empty)
                      (.empty)))
                  (.node 7015458943
                    (.node 7012781023
                      (.empty)
                      (.empty))
                    (.empty))))))
          (.node 9932033431
            (.node 9285894271
              (.node 8294825983
                (.node 7959936997
                  (.node 7374329491
                    (.node 7328424967
                      (.empty)
                      (.empty))
                    (.node 7929351007
                      (.empty)
                      (.empty)))
                  (.node 8262516727
                    (.node 7973957713
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 8589868927
                  (.node 8588296201
                    (.node 8521264897
                      (.empty)
                      (.empty))
                    (.node 8588869633
                      (.empty)
                      (.empty)))
                  (.node 9236905471
                    (.node 8634411007
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 9848137087
                (.node 9580846591
                  (.node 9287581663
                    (.node 9286596607
                      (.empty)
                      (.empty))
                    (.node 9376753663
                      (.empty)
                      (.empty)))
                  (.node 9797894143
                    (.node 9796100023
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 9858112063
                  (.node 9854117887
                    (.node 9852944383
                      (.empty)
                      (.empty))
                    (.node 9854119927
                      (.empty)
                      (.empty)))
                  (.node 9930292951
                    (.node 9921479863
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 12849705151
              (.node 11540594437
                (.node 10441613311
                  (.node 10005446623
                    (.node 9991880671
                      (.empty)
                      (.empty))
                    (.node 10259937283
                      (.empty)
                      (.empty)))
                  (.node 11538514303
                    (.node 10693693741
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 12409793287
                  (.node 12347899903
                    (.node 11541299071
                      (.empty)
                      (.empty))
                    (.node 12348007423
                      (.empty)
                      (.empty)))
                  (.node 12836667391
                    (.node 12409837303
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 13792817473
                (.node 13164511231
                  (.node 12851346943
                    (.node 12851216383
                      (.empty)
                      (.empty))
                    (.node 13162723207
                      (.empty)
                      (.empty)))
                  (.node 13443761311
                    (.node 13343817727
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 13901422207
                  (.node 13824425983
                    (.node 13823351041
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 13958536183
                    (.node 13956087391
                      (.empty)
                      (.empty))
                    (.empty))))))))
      (.node 106787784127
        (.node 36946854913
          (.node 22824925183
            (.node 17244552991
              (.node 16525033471
                (.node 14640478207
                  (.node 14165297407
                    (.node 14043500671
                      (.empty)
                      (.empty))
                    (.node 14165301823
                      (.empty)
                      (.empty)))
                  (.node 15858701941
                    (.node 15313789087
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 17177673727
                  (.node 17045521153
                    (.node 17045517343
                      (.empty)
                      (.empty))
                    (.node 17176690693
                      (.empty)
                      (.empty)))
                  (.node 17179738111
                    (.node 17179737823
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 19593635077
                (.node 18573197311
                  (.node 18473759113
                    (.node 17265684511
                      (.empty)
                      (.empty))
                    (.node 18569796457
                      (.empty)
                      (.empty)))
                  (.node 18756779911
                    (.node 18754610983
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 19983761407
                  (.node 19708510207
                    (.node 19696274167
                      (.empty)
                      (.empty))
                    (.node 19872401407
                      (.empty)
                      (.empty)))
                  (.node 21393342463
                    (.node 20010893311
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 26330267581
              (.node 24722747143
                (.node 24692905981
                  (.node 24595205143
                    (.node 23078305303
                      (.empty)
                      (.empty))
                    (.node 24679237663
                      (.empty)
                      (.empty)))
                  (.node 24695866903
                    (.node 24695611393
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 26322235063
                  (.node 25671135103
                    (.node 25670188927
                      (.empty)
                      (.empty))
                    (.node 25702694911
                      (.empty)
                      (.empty)))
                  (.node 26325446431
                    (.node 26322310381
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 29481556333
                (.node 28311357313
                  (.node 26687635423
                    (.node 26330267647
                      (.empty)
                      (.empty))
                    (.node 27917072383
                      (.empty)
                      (.empty)))
                  (.node 28697678311
                    (.node 28554518527
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 34359670783
                  (.node 34353184807
                    (.node 33178951711
                      (.empty)
                      (.empty))
                    (.node 34355412991
                      (.empty)
                      (.empty)))
                  (.node 36854075263
                    (.node 34594095103
                      (.empty)
                      (.empty))
                    (.empty))))))
          (.node 56123671447
            (.node 42784661287
              (.node 39416479741
                (.node 39184399207
                  (.node 38363162953
                    (.node 37513559737
                      (.empty)
                      (.empty))
                    (.node 38363475967
                      (.empty)
                      (.empty)))
                  (.node 39416471551
                    (.node 39191276983
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 39927204607
                  (.node 39723446143
                    (.node 39432445951
                      (.empty)
                      (.empty))
                    (.node 39728369341
                      (.empty)
                      (.empty)))
                  (.node 41362110721
                    (.node 40018640383
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 52658044927
                (.node 49385811967
                  (.node 49181788741
                    (.node 46162509823
                      (.empty)
                      (.empty))
                    (.node 49383078463
                      (.empty)
                      (.empty)))
                  (.node 51395976703
                    (.node 49391733823
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 55297595167
                  (.node 54862544887
                    (.node 53375270911
                      (.empty)
                      (.empty))
                    (.node 55293404167
                      (.empty)
                      (.empty)))
                  (.node 55834574821
                    (.node 55827679231
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 79489605631
              (.node 68984551423
                (.node 66370154623
                  (.node 66100133887
                    (.node 58561912831
                      (.empty)
                      (.empty))
                    (.node 66178284511
                      (.empty)
                      (.empty)))
                  (.node 68719345663
                    (.node 68706369631
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 73893709831
                  (.node 69063398407
                    (.node 69062738047
                      (.empty)
                      (.empty))
                    (.node 73594040017
                      (.empty)
                      (.empty)))
                  (.node 78383151103
                    (.node 73895247871
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 102791954431
                (.node 98705088511
                  (.node 92324843551
                    (.node 83533755127
                      (.empty)
                      (.empty))
                    (.node 92341615231
                      (.empty)
                      (.empty)))
                  (.node 102680755711
                    (.node 98784053503
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 105321070303
                  (.node 102810779647
                    (.node 102809970751
                      (.empty)
                      (.empty))
                    (.node 105316089511
                      (.empty)
                      (.empty)))
                  (.node 106750803967
                    (.node 106730995213
                      (.empty)
                      (.empty))
                    (.empty)))))))
        (.node 594342313777
          (.node 221189128183
            (.node 157665886207
              (.node 132369342463
                (.node 117989271871
                  (.node 113322343843
                    (.node 111668271103
                      (.empty)
                      (.empty))
                    (.node 113322355711
                      (.empty)
                      (.empty)))
                  (.node 132356569087
                    (.node 127358991967
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 153453903871
                  (.node 137438953471
                    (.node 137421914143
                      (.empty)
                      (.empty))
                    (.node 147790486903
                      (.empty)
                      (.empty)))
                  (.node 156737596831
                    (.node 156730170391
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 196738888831
                (.node 164158916413
                  (.node 157665918967
                    (.node 157665918847
                      (.empty)
                      (.empty))
                    (.node 159708818431
                      (.empty)
                      (.empty)))
                  (.node 184649676097
                    (.node 164158996543
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 211825041943
                  (.node 197543247871
                    (.node 197007570943
                      (.empty)
                      (.empty))
                    (.node 210642140671
                      (.empty)
                      (.empty)))
                  (.node 213501083647
                    (.node 213461990431
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 317958422527
              (.node 276301151743
                (.node 274875736063
                  (.node 264400534861
                    (.node 224494685791
                      (.empty)
                      (.empty))
                    (.node 274827567103
                      (.empty)
                      (.empty)))
                  (.node 276253593631
                    (.node 274877120383
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 313475193631
                  (.node 295580145823
                    (.node 276752758783
                      (.empty)
                      (.empty))
                    (.node 295580991487
                      (.empty)
                      (.empty)))
                  (.node 317486969983
                    (.node 315459510271
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 430121946391
                (.node 393523370263
                  (.node 369232446721
                    (.node 330918821887
                      (.empty)
                      (.empty))
                    (.node 393477777631
                      (.empty)
                      (.empty)))
                  (.node 421284280831
                    (.node 411243118591
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 549655150591
                  (.node 444858177793
                    (.node 438900359101
                      (.empty)
                      (.empty))
                    (.node 471761180353
                      (.empty)
                      (.empty)))
                  (.node 553505521663
                    (.node 549751611391
                      (.empty)
                      (.empty))
                    (.empty))))))
          (.node 2507972732983
            (.node 1182323965951
              (.node 854358006583
                (.node 789737111551
                  (.node 630672326653
                    (.node 630663675391
                      (.empty)
                      (.empty))
                    (.node 639480359191
                      (.empty)
                      (.empty)))
                  (.node 790267741183
                    (.node 790129255423
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 1099301913847
                  (.node 884601257983
                    (.node 877800587263
                      (.empty)
                      (.empty))
                    (.node 898784043007
                      (.empty)
                      (.empty)))
                  (.node 1177504640287
                    (.node 1099301914111
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 1644967768063
                (.node 1576118779903
                  (.node 1261838040823
                    (.node 1253996232703
                      (.empty)
                      (.empty))
                    (.node 1323588368383
                      (.empty)
                      (.empty)))
                  (.node 1642942398463
                    (.node 1580345982847
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 2199023255551
                  (.node 1708008669181
                    (.node 1644972474367
                      (.empty)
                      (.empty))
                    (.node 2199006478303
                      (.empty)
                      (.empty)))
                  (.node 2507801608183
                    (.node 2207302738951
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 4729295863807
              (.node 3747584613697
                (.node 3440975571133
                  (.node 3415391846653
                    (.node 3415391846623
                      (.empty)
                      (.empty))
                    (.node 3416007565063
                      (.empty)
                      (.empty)))
                  (.node 3573405759487
                    (.node 3539053051903
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 4420818427903
                  (.node 4397241073663
                    (.node 3805526056141
                      (.empty)
                      (.empty))
                    (.node 4398012882943
                      (.empty)
                      (.empty)))
                  (.node 4729282333183
                    (.node 4710252180097
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 13157369775103
                (.node 8796093022207
                  (.node 7551313841023
                    (.node 5454388930453
                      (.empty)
                      (.empty))
                    (.node 8796023816191
                      (.empty)
                      (.empty)))
                  (.node 12608950239103
                    (.node 9509477020447
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 15222104224567
                  (.node 14153620127743
                    (.node 14044809396223
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 70355857178623
                    (.node 26319559589887
                      (.empty)
                      (.empty))
                    (.empty)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verifiedComposites_valid : verifiedComposites.valid = true := by decide +kernel

end OMA.FiveLargeRootFrontier

namespace OMA.FiveLargeRootFrontier.With73

/-- The fixed source already supplies 61. The ordinary support after removing
the large binary prime has at most four shifted factors of three. -/
def cutCfg : Cfg where
  cap := 4
  keep := fun c => c != 61
  reject := fun _ _ => false

local instance : Cfg := cutCfg

def xInitial : List ℕ := [61, 37, 31, 23, 19, 13, 11, 7, 5]
def yInitial : List ℕ := [3, 17]
def required : List ℕ := [43, 73]

def x27 : List ℕ := [131071, 8191, 1471, 1117, 191, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c27 : memoMulti verifiedComposites [] yInitial required 1000 x27 131072 (opens x27) (succProd x27) x27.prod = true := by decide +kernel

theorem d27 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x27 yInitial 131072 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c27

def x1926 : List ℕ := [8191, 367, 257, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c1926 : memoMulti verifiedComposites [] yInitial required 1000 x1926 8192 (opens x1926) (succProd x1926) x1926.prod = true := by decide +kernel

theorem d1926 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x1926 yInitial 8192 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c1926

def x1272 : List ℕ := [367, 257, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c1272 : memoMulti verifiedComposites [(x1926,8192)] yInitial required 1000 x1272 2937 (opens x1272) (succProd x1272) x1272.prod = true := by decide +kernel

theorem d1272 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x1272 yInitial 2937 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d1926 C req) _ _ _ c1272

def x4460 : List ℕ := [4194271, 2096893, 1048447, 524287, 131071, 98047, 9343, 8191, 733, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c4460 : memoMulti verifiedComposites [] yInitial required 1000 x4460 16777085 (opens x4460) (succProd x4460) x4460.prod = true := by decide +kernel

theorem d4460 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x4460 yInitial 16777085 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c4460

def x4205 : List ℕ := [131071, 98047, 9343, 8191, 733, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c4205 : memoMulti verifiedComposites [(x4460,16777085)] yInitial required 1000 x4205 524285 (opens x4205) (succProd x4205) x4205.prod = true := by decide +kernel

theorem d4205 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x4205 yInitial 524285 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d4460 C req) _ _ _ c4205

def x3651 : List ℕ := [9343, 8191, 733, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c3651 : memoMulti verifiedComposites [(x4205,524285)] yInitial required 1000 x3651 74745 (opens x3651) (succProd x3651) x3651.prod = true := by decide +kernel

theorem d3651 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x3651 yInitial 74745 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d4205 C req) _ _ _ c3651

def x6847 : List ℕ := [131071, 50221, 25111, 16381, 8191, 733, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c6847 : memoMulti verifiedComposites [] yInitial required 1000 x6847 16777089 (opens x6847) (succProd x6847) x6847.prod = true := by decide +kernel

theorem d6847 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x6847 yInitial 16777089 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c6847

def x6658 : List ℕ := [16381, 8191, 733, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c6658 : memoMulti verifiedComposites [(x6847,16777089)] yInitial required 1000 x6658 16382 (opens x6658) (succProd x6658) x6658.prod = true := by decide +kernel

theorem d6658 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x6658 yInitial 16382 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d6847 C req) _ _ _ c6658

def x2976 : List ℕ := [733, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c2976 : memoMulti verifiedComposites [(x3651,74745), (x6658,16382)] yInitial required 1000 x2976 2933 (opens x2976) (succProd x2976) x2976.prod = true := by decide +kernel

theorem d2976 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x2976 yInitial 2933 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d3651 C req
    · exact d6658 C req) _ _ _ c2976

def x8674 : List ℕ := [1663, 1531, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c8674 : memoMulti verifiedComposites [] yInitial required 1000 x8674 3327 (opens x8674) (succProd x8674) x8674.prod = true := by decide +kernel

theorem d8674 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x8674 yInitial 3327 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c8674

def x9472 : List ℕ := [7591, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c9472 : memoMulti verifiedComposites [] yInitial required 1000 x9472 7592 (opens x9472) (succProd x9472) x9472.prod = true := by decide +kernel

theorem d9472 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x9472 yInitial 7592 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c9472

def x10779 : List ℕ := [16381, 12241, 8191, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c10779 : memoMulti verifiedComposites [] yInitial required 1000 x10779 65525 (opens x10779) (succProd x10779) x10779.prod = true := by decide +kernel

theorem d10779 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x10779 yInitial 65525 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c10779

def x11880 : List ℕ := [24481, 12241, 8191, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c11880 : memoMulti verifiedComposites [] yInitial required 1000 x11880 24482 (opens x11880) (succProd x11880) x11880.prod = true := by decide +kernel

theorem d11880 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x11880 yInitial 24482 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c11880

def x10215 : List ℕ := [8191, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c10215 : memoMulti verifiedComposites [(x10779,65525), (x11880,24482)] yInitial required 1000 x10215 8192 (opens x10215) (succProd x10215) x10215.prod = true := by decide +kernel

theorem d10215 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x10215 yInitial 8192 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d10779 C req
    · exact d11880 C req) _ _ _ c10215

def x13262 : List ℕ := [12241, 11743, 9343, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c13262 : memoMulti verifiedComposites [] yInitial required 1000 x13262 97929 (opens x13262) (succProd x13262) x13262.prod = true := by decide +kernel

theorem d13262 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x13262 yInitial 97929 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c13262

def x15000 : List ℕ := [12553, 12241, 8191, 6277, 6121, 3061, 1531, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c15000 : memoMulti verifiedComposites [] yInitial required 1000 x15000 50213 (opens x15000) (succProd x15000) x15000.prod = true := by decide +kernel

theorem d15000 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x15000 yInitial 50213 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c15000

def x14324 : List ℕ := [8191, 6277, 6121, 3061, 1531, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c14324 : memoMulti verifiedComposites [(x15000,50213)] yInitial required 1000 x14324 8192 (opens x14324) (succProd x14324) x14324.prod = true := by decide +kernel

theorem d14324 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x14324 yInitial 8192 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d15000 C req) _ _ _ c14324

def x16755 : List ℕ := [12241, 11743, 8191, 7591, 6121, 3061, 1531, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c16755 : memoMulti verifiedComposites [] yInitial required 1000 x16755 12242 (opens x16755) (succProd x16755) x16755.prod = true := by decide +kernel

theorem d16755 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x16755 yInitial 12242 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c16755

def x17986 : List ℕ := [6267367, 4194271, 783421, 524287, 391711, 131071, 16381, 12241, 11743, 9343, 8191, 6121, 3061, 1531, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c17986 : memoMulti verifiedComposites [] yInitial required 1000 x17986 12534735 (opens x17986) (succProd x17986) x17986.prod = true := by decide +kernel

theorem d17986 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x17986 yInitial 12534735 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c17986

def x17823 : List ℕ := [16381, 12241, 11743, 9343, 8191, 6121, 3061, 1531, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c17823 : memoMulti verifiedComposites [(x17986,12534735)] yInitial required 1000 x17823 65525 (opens x17823) (succProd x17823) x17823.prod = true := by decide +kernel

theorem d17823 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x17823 yInitial 65525 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d17986 C req) _ _ _ c17823

def x14322 : List ℕ := [6121, 3061, 1531, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c14322 : memoMulti verifiedComposites [(x14324,8192), (x16755,12242), (x17823,65525)] yInitial required 1000 x14322 6122 (opens x14322) (succProd x14322) x14322.prod = true := by decide +kernel

theorem d14322 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x14322 yInitial 6122 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d14324 C req
    · exact d16755 C req
    · exact d17823 C req) _ _ _ c14322

def x8592 : List ℕ := [1531, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c8592 : memoMulti verifiedComposites [(x8674,3327), (x9472,7592), (x10215,8192), (x13262,97929), (x14322,6122)] yInitial required 1000 x8592 1532 (opens x8592) (succProd x8592) x8592.prod = true := by decide +kernel

theorem d8592 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x8592 yInitial 1532 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d8674 C req
    · exact d9472 C req
    · exact d10215 C req
    · exact d13262 C req
    · exact d14322 C req) _ _ _ c8592

def x11 : List ℕ := [73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c11 : memoMulti verifiedComposites [(x27,131072), (x1272,2937), (x2976,2933), (x8592,1532)] yInitial required 1000 x11 147 (opens x11) (succProd x11) x11.prod = true := by decide +kernel

theorem d11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x11 yInitial 147 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d27 C req
    · exact d1272 C req
    · exact d2976 C req
    · exact d8592 C req) _ _ _ c11

def x20814 : List ℕ := [103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

theorem d20814 {m : ℕ} {P : Finset ℕ} (_ : Ctx P m) (req : ∀ q∈required,q∈P) : St P x20814 yInitial 104 → False := by
  intro st
  exact (by decide : 73 ∉ x20814) (st.2.2.2 73 (req 73 (by decide)) (by decide))

def x137646 : List ℕ := [127, 73, 47, 61, 37, 31, 23, 19, 13, 11, 7, 5]

theorem d137646 {m : ℕ} {P : Finset ℕ} (_ : Ctx P m) (req : ∀ q∈required,q∈P) : St P x137646 yInitial 1017 → False := by
  intro st
  exact (by decide : 43 ∉ x137646) (st.2.2.2 43 (req 43 (by decide)) (by decide))

def x147366 : List ℕ := [367, 127, 103, 47, 61, 37, 31, 23, 19, 13, 11, 7, 5]

theorem d147366 {m : ℕ} {P : Finset ℕ} (_ : Ctx P m) (req : ∀ q∈required,q∈P) : St P x147366 yInitial 735 → False := by
  intro st
  exact (by decide : 43 ∉ x147366) (st.2.2.2 43 (req 43 (by decide)) (by decide))

def x150529 : List ℕ := [61, 37, 31, 23, 19, 13, 11, 7, 5]

theorem d150529 {m : ℕ} {P : Finset ℕ} (_ : Ctx P m) (req : ∀ q∈required,q∈P) : St P x150529 yInitial 65 → False := by
  intro st
  exact (by decide : 43 ∉ x150529) (st.2.2.2 43 (req 43 (by decide)) (by decide))

def x4 : List ℕ := [61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c4 : memoMulti verifiedComposites [(x11,147), (x20814,104), (x137646,1017), (x147366,735), (x150529,65)] yInitial required 1000 x4 33 (opens x4) (succProd x4) x4.prod = true := by decide +kernel

theorem d4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x4 yInitial 33 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d11 C req
    · exact d20814 C req
    · exact d137646 C req
    · exact d147366 C req
    · exact d150529 C req) _ _ _ c4

set_option maxHeartbeats 0 in
theorem c0 : memoMulti verifiedComposites [(x4,33)] yInitial required 1000 xInitial 3 (opens xInitial) (succProd xInitial) xInitial.prod = true := by decide +kernel

theorem certified {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P xInitial yInitial 3 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d4 C req) _ _ _ c0

end OMA.FiveLargeRootFrontier.With73

namespace OMA.FiveLargeRootFrontier.Without367

/-- The fixed source already supplies 61. The ordinary support after removing
the large binary prime has at most four shifted factors of three. -/
def cutCfg : Cfg where
  cap := 4
  keep := fun c => c != 61
  reject := fun _ _ => false

local instance : Cfg := cutCfg

def xInitial : List ℕ := [61, 37, 31, 23, 19, 13, 11, 7, 5]
def yInitial : List ℕ := [3, 17, 367]
def required : List ℕ := [43]

def x27 : List ℕ := [131071, 8191, 1471, 1117, 191, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c27 : memoMulti verifiedComposites [] yInitial required 1000 x27 131072 (opens x27) (succProd x27) x27.prod = true := by decide +kernel

theorem d27 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x27 yInitial 131072 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c27

def x1272 : List ℕ := [367, 257, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

theorem d1272 {m : ℕ} {P : Finset ℕ} (_ : Ctx P m) (req : ∀ q∈required,q∈P) : St P x1272 yInitial 2937 → False := by
  intro st
  exact (st.2.2.1 367 (by decide)) (st.1 367 (by decide))

def x2976 : List ℕ := [733, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

theorem d2976 {m : ℕ} {P : Finset ℕ} (_ : Ctx P m) (req : ∀ q∈required,q∈P) : St P x2976 yInitial 2933 → False := by
  intro st
  exact (st.2.2.1 367 (by decide)) (st.1 367 (by decide))

def x8592 : List ℕ := [1531, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

theorem d8592 {m : ℕ} {P : Finset ℕ} (_ : Ctx P m) (req : ∀ q∈required,q∈P) : St P x8592 yInitial 1532 → False := by
  intro st
  exact (st.2.2.1 367 (by decide)) (st.1 367 (by decide))

def x11 : List ℕ := [73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c11 : memoMulti verifiedComposites [(x27,131072), (x1272,2937), (x2976,2933), (x8592,1532)] yInitial required 1000 x11 147 (opens x11) (succProd x11) x11.prod = true := by decide +kernel

theorem d11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x11 yInitial 147 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d27 C req
    · exact d1272 C req
    · exact d2976 C req
    · exact d8592 C req) _ _ _ c11

def x20853 : List ℕ := [3181, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

theorem d20853 {m : ℕ} {P : Finset ℕ} (_ : Ctx P m) (req : ∀ q∈required,q∈P) : St P x20853 yInitial 101793 → False := by
  intro st
  exact (st.2.2.1 367 (by decide)) (st.1 367 (by decide))

def x22235 : List ℕ := [5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

theorem d22235 {m : ℕ} {P : Finset ℕ} (_ : Ctx P m) (req : ∀ q∈required,q∈P) : St P x22235 yInitial 5504 → False := by
  intro st
  exact (st.2.2.1 367 (by decide)) (st.1 367 (by decide))

def x56569 : List ℕ := [367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

theorem d56569 {m : ℕ} {P : Finset ℕ} (_ : Ctx P m) (req : ∀ q∈required,q∈P) : St P x56569 yInitial 5873 → False := by
  intro st
  exact (st.2.2.1 367 (by decide)) (st.1 367 (by decide))

def x106778 : List ℕ := [3181, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c106778 : memoMulti verifiedComposites [] yInitial required 1000 x106778 12725 (opens x106778) (succProd x106778) x106778.prod = true := by decide +kernel

theorem d106778 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x106778 yInitial 12725 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c106778

def x108380 : List ℕ := [524287, 262111, 131071, 94207, 9397, 8191, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c108380 : memoMulti verifiedComposites [] yInitial required 1000 x108380 524288 (opens x108380) (succProd x108380) x108380.prod = true := by decide +kernel

theorem d108380 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x108380 yInitial 524288 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c108380

def x107861 : List ℕ := [131071, 94207, 9397, 8191, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c107861 : memoMulti verifiedComposites [(x108380,524288)] yInitial required 1000 x107861 131072 (opens x107861) (succProd x107861) x107861.prod = true := by decide +kernel

theorem d107861 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x107861 yInitial 131072 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d108380 C req) _ _ _ c107861

def x109569 : List ℕ := [98047, 9397, 8191, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c109569 : memoMulti verifiedComposites [] yInitial required 1000 x109569 98048 (opens x109569) (succProd x109569) x109569.prod = true := by decide +kernel

theorem d109569 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x109569 yInitial 98048 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c109569

def x107640 : List ℕ := [9397, 8191, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c107640 : memoMulti verifiedComposites [(x107861,131072), (x109569,98048)] yInitial required 1000 x107640 75177 (opens x107640) (succProd x107640) x107640.prod = true := by decide +kernel

theorem d107640 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x107640 yInitial 75177 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d107861 C req
    · exact d109569 C req) _ _ _ c107640

def x112080 : List ℕ := [4811581, 2405791, 524287, 524221, 262111, 131071, 75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c112080 : memoMulti verifiedComposites [] yInitial required 1000 x112080 4811582 (opens x112080) (succProd x112080) x112080.prod = true := by decide +kernel

theorem d112080 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x112080 yInitial 4811582 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c112080

def x111380 : List ℕ := [524287, 524221, 262111, 131071, 75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c111380 : memoMulti verifiedComposites [(x112080,4811582)] yInitial required 1000 x111380 1048575 (opens x111380) (succProd x111380) x111380.prod = true := by decide +kernel

theorem d111380 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x111380 yInitial 1048575 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d112080 C req) _ _ _ c111380

def x111307 : List ℕ := [131071, 75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c111307 : memoMulti verifiedComposites [(x111380,1048575)] yInitial required 1000 x111307 131072 (opens x111307) (succProd x111307) x111307.prod = true := by decide +kernel

theorem d111307 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x111307 yInitial 131072 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d111380 C req) _ _ _ c111307

def x110776 : List ℕ := [37591, 13183, 8191, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c110776 : memoMulti verifiedComposites [(x111307,131072)] yInitial required 1000 x110776 37592 (opens x110776) (succProd x110776) x110776.prod = true := by decide +kernel

theorem d110776 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x110776 yInitial 37592 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d111307 C req) _ _ _ c110776

def x116509 : List ℕ := [1048573, 524287, 407221, 131071, 52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c116509 : memoMulti verifiedComposites [] yInitial required 1000 x116509 2097147 (opens x116509) (succProd x116509) x116509.prod = true := by decide +kernel

theorem d116509 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x116509 yInitial 2097147 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c116509

def x116504 : List ℕ := [407221, 131071, 52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c116504 : memoMulti verifiedComposites [(x116509,2097147)] yInitial required 1000 x116504 407222 (opens x116504) (succProd x116504) x116504.prod = true := by decide +kernel

theorem d116504 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x116504 yInitial 407222 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d116509 C req) _ _ _ c116504

def x115974 : List ℕ := [131071, 52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c115974 : memoMulti verifiedComposites [(x116504,407222)] yInitial required 1000 x115974 262143 (opens x115974) (succProd x115974) x115974.prod = true := by decide +kernel

theorem d115974 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x115974 yInitial 262143 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d116504 C req) _ _ _ c115974

def x115009 : List ℕ := [52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c115009 : memoMulti verifiedComposites [(x115974,262143)] yInitial required 1000 x115009 52322 (opens x115009) (succProd x115009) x115009.prod = true := by decide +kernel

theorem d115009 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x115009 yInitial 52322 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d115974 C req) _ _ _ c115009

def x118970 : List ℕ := [524287, 131071, 98047, 94207, 75181, 37591, 16381, 8191, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c118970 : memoMulti verifiedComposites [] yInitial required 1000 x118970 2097149 (opens x118970) (succProd x118970) x118970.prod = true := by decide +kernel

theorem d118970 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x118970 yInitial 2097149 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c118970

def x107633 : List ℕ := [8191, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c107633 : memoMulti verifiedComposites [(x107640,75177), (x110776,37592), (x115009,52322), (x118970,2097149)] yInitial required 1000 x107633 8192 (opens x107633) (succProd x107633) x107633.prod = true := by decide +kernel

theorem d107633 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x107633 yInitial 8192 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d107640 C req
    · exact d110776 C req
    · exact d115009 C req
    · exact d118970 C req) _ _ _ c107633

def x120445 : List ℕ := [18793, 13183, 9397, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c120445 : memoMulti verifiedComposites [] yInitial required 1000 x120445 75173 (opens x120445) (succProd x120445) x120445.prod = true := by decide +kernel

theorem d120445 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x120445 yInitial 75173 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c120445

def x121609 : List ℕ := [18793, 15823, 13183, 9397, 8191, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c121609 : memoMulti verifiedComposites [] yInitial required 1000 x121609 75173 (opens x121609) (succProd x121609) x121609.prod = true := by decide +kernel

theorem d121609 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x121609 yInitial 75173 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c121609

def x122486 : List ℕ := [150343, 131071, 18793, 16381, 13183, 9397, 8191, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c122486 : memoMulti verifiedComposites [] yInitial required 1000 x122486 300687 (opens x122486) (succProd x122486) x122486.prod = true := by decide +kernel

theorem d122486 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x122486 yInitial 300687 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c122486

def x123504 : List ℕ := [18793, 16381, 15823, 9397, 8191, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c123504 : memoMulti verifiedComposites [] yInitial required 1000 x123504 75173 (opens x123504) (succProd x123504) x123504.prod = true := by decide +kernel

theorem d123504 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x123504 yInitial 75173 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c123504

def x121576 : List ℕ := [8191, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c121576 : memoMulti verifiedComposites [(x121609,75173), (x122486,300687), (x123504,75173)] yInitial required 1000 x121576 8192 (opens x121576) (succProd x121576) x121576.prod = true := by decide +kernel

theorem d121576 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x121576 yInitial 8192 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d121609 C req
    · exact d122486 C req
    · exact d123504 C req) _ _ _ c121576

def x126935 : List ℕ := [4194271, 524287, 262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c126935 : memoMulti verifiedComposites [] yInitial required 1000 x126935 8388543 (opens x126935) (succProd x126935) x126935.prod = true := by decide +kernel

theorem d126935 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x126935 yInitial 8388543 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c126935

def x126370 : List ℕ := [524287, 262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c126370 : memoMulti verifiedComposites [(x126935,8388543)] yInitial required 1000 x126370 2097149 (opens x126370) (succProd x126370) x126370.prod = true := by decide +kernel

theorem d126370 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x126370 yInitial 2097149 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d126935 C req) _ _ _ c126370

def x125168 : List ℕ := [262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c125168 : memoMulti verifiedComposites [(x126370,2097149)] yInitial required 1000 x125168 262112 (opens x125168) (succProd x125168) x125168.prod = true := by decide +kernel

theorem d125168 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x125168 yInitial 262112 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d126370 C req) _ _ _ c125168

def x128308 : List ℕ := [131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c128308 : memoMulti verifiedComposites [] yInitial required 1000 x128308 262143 (opens x128308) (succProd x128308) x128308.prod = true := by decide +kernel

theorem d128308 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x128308 yInitial 262143 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c128308

def x129923 : List ℕ := [1048573, 524287, 131071, 16381, 12721, 8191, 6361, 3181, 1471, 617, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c129923 : memoMulti verifiedComposites [] yInitial required 1000 x129923 2097147 (opens x129923) (succProd x129923) x129923.prod = true := by decide +kernel

theorem d129923 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x129923 yInitial 2097147 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c129923

def x125126 : List ℕ := [1471, 617, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c125126 : memoMulti verifiedComposites [(x125168,262112), (x128308,262143), (x129923,2097147)] yInitial required 1000 x125126 1472 (opens x125126) (succProd x125126) x125126.prod = true := by decide +kernel

theorem d125126 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x125126 yInitial 1472 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d125168 C req
    · exact d128308 C req
    · exact d129923 C req) _ _ _ c125126

def x132345 : List ℕ := [65983, 37591, 8191, 1471, 1031, 823, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c132345 : memoMulti verifiedComposites [] yInitial required 1000 x132345 65984 (opens x132345) (succProd x132345) x132345.prod = true := by decide +kernel

theorem d132345 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x132345 yInitial 65984 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c132345

def x132343 : List ℕ := [8191, 1471, 1031, 823, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c132343 : memoMulti verifiedComposites [(x132345,65984)] yInitial required 1000 x132343 32765 (opens x132343) (succProd x132343) x132343.prod = true := by decide +kernel

theorem d132343 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x132343 yInitial 32765 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d132345 C req) _ _ _ c132343

def x134921 : List ℕ := [8191, 6091, 5503, 1523, 1471, 823, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c134921 : memoMulti verifiedComposites [] yInitial required 1000 x134921 32765 (opens x134921) (succProd x134921) x134921.prod = true := by decide +kernel

theorem d134921 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x134921 yInitial 32765 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c134921

def x134303 : List ℕ := [1471, 823, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c134303 : memoMulti verifiedComposites [(x134921,32765)] yInitial required 1000 x134303 1472 (opens x134303) (succProd x134303) x134303.prod = true := by decide +kernel

theorem d134303 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x134303 yInitial 1472 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d134921 C req) _ _ _ c134303

def x131880 : List ℕ := [823, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c131880 : memoMulti verifiedComposites [(x132343,32765), (x134303,1472)] yInitial required 1000 x131880 824 (opens x131880) (succProd x131880) x131880.prod = true := by decide +kernel

theorem d131880 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x131880 yInitial 824 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d132343 C req
    · exact d134303 C req) _ _ _ c131880

def x125123 : List ℕ := [127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c125123 : memoMulti verifiedComposites [(x125126,1472), (x131880,824)] yInitial required 1000 x125123 509 (opens x125123) (succProd x125123) x125123.prod = true := by decide +kernel

theorem d125123 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x125123 yInitial 509 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d125126 C req
    · exact d131880 C req) _ _ _ c125123

def x20818 : List ℕ := [127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c20818 : memoMulti verifiedComposites [(x20853,101793), (x22235,5504), (x56569,5873), (x106778,12725), (x107633,8192), (x120445,75173), (x121576,8192), (x125123,509)] yInitial required 1000 x20818 255 (opens x20818) (succProd x20818) x20818.prod = true := by decide +kernel

theorem d20818 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x20818 yInitial 255 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d20853 C req
    · exact d22235 C req
    · exact d56569 C req
    · exact d106778 C req
    · exact d107633 C req
    · exact d120445 C req
    · exact d121576 C req
    · exact d125123 C req) _ _ _ c20818

def x20814 : List ℕ := [103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c20814 : memoMulti verifiedComposites [(x20818,255)] yInitial required 1000 x20814 104 (opens x20814) (succProd x20814) x20814.prod = true := by decide +kernel

theorem d20814 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x20814 yInitial 104 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d20818 C req) _ _ _ c20814

def x137646 : List ℕ := [127, 73, 47, 61, 37, 31, 23, 19, 13, 11, 7, 5]

theorem d137646 {m : ℕ} {P : Finset ℕ} (_ : Ctx P m) (req : ∀ q∈required,q∈P) : St P x137646 yInitial 1017 → False := by
  intro st
  exact (by decide : 43 ∉ x137646) (st.2.2.2 43 (req 43 (by decide)) (by decide))

def x147366 : List ℕ := [367, 127, 103, 47, 61, 37, 31, 23, 19, 13, 11, 7, 5]

theorem d147366 {m : ℕ} {P : Finset ℕ} (_ : Ctx P m) (req : ∀ q∈required,q∈P) : St P x147366 yInitial 735 → False := by
  intro st
  exact (st.2.2.1 367 (by decide)) (st.1 367 (by decide))

def x150529 : List ℕ := [61, 37, 31, 23, 19, 13, 11, 7, 5]

theorem d150529 {m : ℕ} {P : Finset ℕ} (_ : Ctx P m) (req : ∀ q∈required,q∈P) : St P x150529 yInitial 65 → False := by
  intro st
  exact (by decide : 43 ∉ x150529) (st.2.2.2 43 (req 43 (by decide)) (by decide))

def x4 : List ℕ := [61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c4 : memoMulti verifiedComposites [(x11,147), (x20814,104), (x137646,1017), (x147366,735), (x150529,65)] yInitial required 1000 x4 33 (opens x4) (succProd x4) x4.prod = true := by decide +kernel

theorem d4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x4 yInitial 33 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d11 C req
    · exact d20814 C req
    · exact d137646 C req
    · exact d147366 C req
    · exact d150529 C req) _ _ _ c4

set_option maxHeartbeats 0 in
theorem c0 : memoMulti verifiedComposites [(x4,33)] yInitial required 1000 xInitial 3 (opens xInitial) (succProd xInitial) xInitial.prod = true := by decide +kernel

theorem certified {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P xInitial yInitial 3 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d4 C req) _ _ _ c0

end OMA.FiveLargeRootFrontier.Without367

namespace OMA.FiveLargeRootFrontier

private theorem initial_state {T : Finset ℕ} {x : ℕ} {X Y : List ℕ}
    (hp : ∀ q∈T, q.Prime ∧ q≠2) (excluded : ∀y∈Y, y∉T)
    (known : ∀ q∈({5,7,11,13,19,23,31,61}:Finset ℕ), q∈T)
    (hx : x∈T) (hn : X.Nodup)
    (inc : ∀q∈X, q∈({5,7,11,13,19,23,31,61}:Finset ℕ) ∨ q=x) :
    St T X Y 3 := by
  refine ⟨?_,hn,excluded,?_⟩
  · intro q hq
    rcases inc q hq with h | rfl
    · exact known q h
    · exact hx
  · intro q hq small
    obtain ⟨hq1,hq2⟩ := hp _ hq
    have := hq1.two_le
    omega

end OMA.FiveLargeRootFrontier

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
open OMA.FiveLargeRootFrontier in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3_H1_R1_H2_R1.H2 := by
  let _ : Cfg := With73.cutCfg
  refine ⟨0, ?_⟩
  intro n hn hu he h33 n17 known witness h37 h43 alternative
  let a := padicValNat 2 n
  change a ≤ 0
  by_cases ha : a=0
  · exact Nat.le_of_eq ha
  have hm : 512 ≤ a :=
    (show 512 ≤ 2^33 by decide).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) h33)
  obtain ⟨R,pr,big,_lift,paid,bin,dvdn⟩ := witness
  obtain ⟨hp,h3,memOrd,E⟩ := ZeroBudgetRoot.ordinary hn hu he
  have floorR : 2^46 ≤ R := Nat.le_of_succ_le big
  have r3 := (show 3 < 2^46 by decide).trans_le floorR
  have hr := (memOrd R pr ((show 2 < 3 by decide).trans r3).ne' r3.ne').mpr dvdn
  have modR : R%3 = 2 := by
    clear * - paid
    omega
  obtain ⟨hpT,n3,up,lo,cap,s1,s3,s6,no61⟩ :=
    ZeroBudgetRoot.frontier hp h3 hr floorR modR bin E
  let T := ((n.primeFactors.erase 2).erase 3).erase R
  have ctx : Ctx T a := {
    hP := hpT
    E := up
    lower := by convert lo using 1; norm_num [a,T]
    s1 := s1
    s3 := s3
    s6 := s6
    keep := by
      intro c p h hd
      change (c != 61) = true
      apply bne_iff_ne.mpr
      rintro rfl
      exact no61 p h hd
    seed := by intros; rfl
    led := cap
    hm := hm
  }
  have embed {q : ℕ} (hq : q.Prime ∧ q≠2 ∧ q≠3 ∧ q < 2^46) (hqn : q∣n) : q∈T := by
    apply Finset.mem_erase.mpr
    exact ⟨(hq.2.2.2.trans_le floorR).ne, (memOrd q hq.1 hq.2.1 hq.2.2.1).mpr hqn⟩
  have base : ∀q∈({5,7,11,13,19,23,31,61}:Finset ℕ), q∈T := by
    have small : ∀q∈({5,7,11,13,19,23,31,61}:Finset ℕ),
        q.Prime ∧ q≠2 ∧ q≠3 ∧ q < 2^46 := by decide +kernel
    exact fun q h => embed (small q h) (known q h)
  have n3T : 3∉T := n3
  have n17T : 17∉T := fun h => n17 ((memOrd 17 (by decide) (by decide) (by decide)).mp (Finset.mem_of_mem_erase h))
  rcases alternative with has73 | no367
  · have exc : ∀ y∈With73.yInitial,y∉T := by simp [With73.yInitial,n3T,n17T]
    have req : ∀ q∈With73.required,q∈T := by
      intro q hq
      simp only [With73.required,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl
      · exact embed (by decide) h43
      · exact embed (by decide) has73
    exact (With73.certified ctx req
      (initial_state hpT exc base (embed (q:=37) (by decide) h37) (by decide) (by decide))).elim
  · have n367T : 367∉T := fun h => no367 ((memOrd 367 (by decide) (by decide) (by decide)).mp
      (Finset.mem_of_mem_erase h))
    have exc : ∀ y∈Without367.yInitial,y∉T := by
      simp [Without367.yInitial,n3T,n17T,n367T]
    have req : ∀ q∈Without367.required,q∈T := by
      intro q hq
      simp only [Without367.required,List.mem_cons,List.not_mem_nil,or_false] at hq
      subst q
      exact embed (by decide) h43
    exact (Without367.certified ctx req
      (initial_state hpT exc base (embed (q:=37) (by decide) h37) (by decide) (by decide))).elim
