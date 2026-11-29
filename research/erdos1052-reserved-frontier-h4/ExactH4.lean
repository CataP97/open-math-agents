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
  .node 1241211317
    (.node 82777361
      (.node 12581311
        (.node 1738111
          (.node 433933
            (.node 105463
              (.node 56387
                (.node 32761
                  (.node 12191
                    (.node 3551
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 39547
                    (.node 33017
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 98303
                  (.node 98291
                    (.node 91451
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 104647
                    (.node 104641
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 195067
                (.node 140927
                  (.node 121801
                    (.node 113653
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 158203
                    (.node 150361
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 225551
                  (.node 196607
                    (.node 195583
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 418567
                    (.node 227327
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 869047
              (.node 632783
                (.node 627863
                  (.node 560011
                    (.node 451091
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 632767
                    (.node 627883
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 731707
                  (.node 731701
                    (.node 651787
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 868981
                    (.node 814441
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 1265567
                (.node 975607
                  (.node 975487
                    (.node 902107
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 1202911
                    (.node 1133617
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 1501183
                  (.node 1491487
                    (.node 1303583
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 1674367
                    (.node 1572863
                      (.empty)
                      (.empty))
                    (.empty))))))
          (.node 4039201
            (.node 2903981
              (.node 1950967
                (.node 1809151
                  (.node 1804367
                    (.node 1804343
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 1818493
                    (.node 1818463
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 2531071
                  (.node 2096767
                    (.node 2080513
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 2607151
                    (.node 2531327
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 3348607
                (.node 3121147
                  (.node 3006463
                    (.node 2926463
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 3257767
                    (.node 3145343
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 3608687
                  (.node 3476191
                    (.node 3400853
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 3637247
                    (.node 3608831
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 8391821
              (.node 6242303
                (.node 5062627
                  (.node 5023103
                    (.node 4509247
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 6241541
                    (.node 5593813
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 6952447
                  (.node 6942973
                    (.node 6291407
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 8387551
                    (.node 7217647
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 9773327
                (.node 9019391
                  (.node 8948903
                    (.node 8452607
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 9676231
                    (.node 9601453
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 11707291
                  (.node 11705783
                    (.node 11614403
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 11707327
                    (.empty)
                    (.empty)))))))
        (.node 38792353
          (.node 25162727
            (.node 19246321
              (.node 16775167
                (.node 16156807
                  (.node 13904767
                    (.node 13903711
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 16775071
                    (.node 16646143
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 17897783
                  (.node 16817167
                    (.node 16777087
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 18037247
                    (.node 18036973
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 20250623
                (.node 19546507
                  (.node 19304287
                    (.node 19246333
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 20091583
                    (.node 19546607
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 23414527
                  (.node 22378183
                    (.node 20720443
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 25162723
                    (.node 23414591
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 31219711
              (.node 27809791
                (.node 26968063
                  (.node 25165631
                    (.node 25162751
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 27592273
                    (.node 27000703
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 28946431
                  (.node 28870591
                    (.node 28870507
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 31215607
                    (.node 29097983
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 35840767
                (.node 33546263
                  (.node 33288223
                    (.node 32269591
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 33562883
                    (.node 33550207
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 38494207
                  (.node 38492647
                    (.node 36231751
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 38704927
                    (.node 38608567
                      (.empty)
                      (.empty))
                    (.empty))))))
          (.node 58188863
            (.node 50325503
              (.node 41714303
                (.node 40500223
                  (.node 40496297
                    (.node 38797237
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 40501247
                    (.node 40500727
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 48103423
                  (.node 46829567
                    (.node 46829183
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 50325427
                    (.node 48470423
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 52124287
                (.node 50331503
                  (.node 50331263
                    (.node 50331251
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 50331647
                    (.node 50331583
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 57608723
                  (.node 53579521
                    (.node 53576671
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 58062331
                    (.node 57739007
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 71591231
              (.node 67092503
                (.node 62431231
                  (.node 62430847
                    (.node 58195967
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 66576193
                    (.node 62438911
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 67125763
                  (.node 67096573
                    (.node 67092527
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 67620863
                    (.node 67125767
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 77416447
                (.node 72148991
                  (.node 72146323
                    (.node 71591423
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 76986367
                    (.node 72551551
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 78186607
                  (.node 78186431
                    (.node 77594623
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 78186623
                    (.empty)
                    (.empty))))))))
      (.node 312745687
        (.node 165554723
          (.node 124878253
            (.node 100650911
              (.node 93646831
                (.node 89456767
                  (.node 89456701
                    (.node 83428607
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 89512693
                    (.node 89511943
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 93658351
                  (.node 93657847
                    (.node 93646843
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 100650463
                    (.node 96940847
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 116124563
                (.node 104248831
                  (.node 103434313
                    (.node 100651007
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 115477931
                    (.node 115217447
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 123903223
                  (.node 116377727
                    (.node 116377061
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 124863601
                    (.node 124861951
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 153623263
              (.node 135241723
                (.node 134185003
                  (.node 133168897
                    (.node 124878847
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 134216671
                    (.node 134193151
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 144293887
                  (.node 143182463
                    (.node 135241727
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 144310267
                    (.node 144295807
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 156373247
                (.node 155188951
                  (.node 155188063
                    (.node 155170153
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 156372863
                    (.node 156372847
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 161985211
                  (.node 161985191
                    (.node 161984597
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 165553643
                    (.node 162004223
                      (.empty)
                      (.empty))
                    (.empty))))))
          (.node 230965243
            (.node 193880227
              (.node 178913341
                (.node 166858687
                  (.node 166857727
                    (.node 165555167
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 178913311
                    (.node 166858751
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 187315903
                  (.node 185853323
                    (.node 178913407
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 192389473
                    (.node 190909951
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 208497151
                (.node 201300863
                  (.node 199753727
                    (.node 199752197
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 201326591
                    (.node 201301823
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 217654607
                  (.node 214318087
                    (.node 214292941
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 230956031
                    (.node 230434277
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 286364227
              (.node 268369967
                (.node 232783427
                  (.node 232754567
                    (.node 232249151
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 266337541
                    (.node 249756511
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 268534633
                  (.node 268370303
                    (.node 268370111
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 270450437
                    (.node 268535831
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 307953661
                (.node 290206141
                  (.node 288591871
                    (.node 286364543
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 307246273
                    (.node 307245703
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 310302401
                  (.node 309665791
                    (.node 309665527
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 310303163
                    (.empty)
                    (.empty)))))))
        (.node 749268943
          (.node 461911721
            (.node 399506693
              (.node 374633341
                (.node 324005881
                  (.node 323968783
                    (.node 312746431
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 358001893
                    (.node 324005887
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 384778213
                  (.node 374636543
                    (.node 374635903
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 399504407
                    (.node 387763391
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 413737033
                (.node 402604031
                  (.node 402603583
                    (.node 402602491
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 402652391
                    (.node 402652031
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 435309283
                  (.node 432012487
                    (.node 428638207
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 441479263
                    (.node 435309311
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 537072203
              (.node 499511293
                (.node 465510467
                  (.node 465509111
                    (.node 465508543
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 499454341
                    (.node 465566411
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 536740223
                  (.node 517017847
                    (.node 503326391
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 536870911
                    (.node 536803327
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 647940767
                (.node 577241087
                  (.node 577183231
                    (.node 572729063
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 625492991
                    (.node 620680327
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 715653247
                  (.node 648011743
                    (.node 648011647
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 716102143
                    (.empty)
                    (.empty))))))
          (.node 923856253
            (.node 805304783
              (.node 775460747
                (.node 769560823
                  (.node 763548637
                    (.node 749269523
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 769654783
                    (.node 769652581
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 805206847
                  (.node 805204991
                    (.node 798913057
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 805300031
                    (.node 805206911
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 889905151
                (.node 863920327
                  (.node 805306367
                    (.node 805305343
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 864026623
                    (.node 864024151
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 923823443
                  (.node 921737111
                    (.node 896700641
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 923856181
                    (.node 923824127
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 1006652783
              (.node 931135483
                (.node 931016791
                  (.node 928996511
                    (.node 928992971
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 931128161
                    (.node 931018223
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 999026047
                  (.node 999023161
                    (.node 998893561
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 1006652561
                    (.node 1006650311
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 1145459647
                (.node 1073733631
                  (.node 1073480063
                    (.node 1034035711
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 1145456911
                    (.node 1074147343
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 1160824831
                  (.node 1154480707
                    (.node 1145462783
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 1231805257
                    (.empty)
                    (.empty)))))))))
    (.node 18428090143
      (.node 4294967293
        (.node 2483008357
          (.node 1610609551
            (.node 1527283711
              (.node 1324437791
                (.node 1250982911
                  (.node 1241511541
                    (.node 1241212507
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 1296039907
                    (.node 1285908527
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 1498525663
                  (.node 1498349311
                    (.node 1334857723
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 1498539071
                    (.node 1498533367
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 1610406911
                (.node 1597833227
                  (.node 1597826623
                    (.node 1539121663
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 1598026267
                    (.node 1598017583
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 1610600423
                  (.node 1610414591
                    (.node 1610414587
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 1610608127
                    (.node 1610600447
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 1862256751
              (.node 1741237151
                (.node 1728049951
                  (.node 1727839831
                    (.node 1654946143
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 1741236863
                    (.node 1741236851
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 1847717881
                  (.node 1793401283
                    (.node 1765914613
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 1862256323
                    (.node 1862036447
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 2147213311
                (.node 1998061567
                  (.node 1862266831
                    (.node 1862265641
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 2146962431
                    (.node 2130702367
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 2308767743
                  (.node 2290925563
                    (.node 2163867647
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 2482424941
                    (.node 2463529183
                      (.empty)
                      (.empty))
                    (.empty))))))
          (.node 3455681311
            (.node 2997078143
              (.node 2669723647
                (.node 2592076567
                  (.node 2592065533
                    (.node 2501971903
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 2648875583
                    (.node 2592079871
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 2862616573
                  (.node 2862614527
                    (.node 2862613471
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 2864406133
                    (.node 2864405911
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 3221200841
                (.node 3196059583
                  (.node 3078594913
                    (.node 3054559231
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 3220827391
                    (.node 3220819933
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 3221225471
                  (.node 3221218303
                    (.node 3221200847
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 3455266901
                    (.node 3335555401
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 3724537213
              (.node 3695435767
                (.node 3482473727
                  (.node 3456096607
                    (.node 3456079303
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 3531843583
                    (.node 3482474287
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 3724072861
                  (.node 3724067167
                    (.node 3715971887
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 3724512647
                    (.node 3724083743
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 4293921791
                (.node 4136142847
                  (.node 4103824093
                    (.node 3996090367
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 4293920207
                    (.node 4261404481
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 4294443007
                  (.node 4294436863
                    (.node 4293924343
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 4294959103
                    (.empty)
                    (.empty)))))))
        (.node 10368188407
          (.node 6671094421
            (.node 5184094207
              (.node 4927258591
                (.node 4617928703
                  (.node 4617922831
                    (.node 4617918427
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 4927058911
                    (.node 4915931263
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 4954652671
                  (.node 4954648561
                    (.node 4954629181
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 4966046167
                    (.node 4965430783
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 6392111071
                (.node 5994135551
                  (.node 5728789993
                    (.node 5297751167
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 6391332911
                    (.node 6157226527
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 6442400057
                  (.node 6442400023
                    (.node 6441658351
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 6442450943
                    (.node 6442438271
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 9163702243
              (.node 7991148511
                (.node 7119306751
                  (.node 7063668223
                    (.node 6911368063
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 7449062591
                    (.node 7448131967
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 8588869633
                  (.node 8521777213
                    (.node 7992208381
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 9163654561
                    (.node 8589868927
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 9932033431
                (.node 9831879751
                  (.node 9286596607
                    (.node 9235857151
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 9854517247
                    (.node 9854489053
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 10007812063
                  (.node 9932083453
                    (.node 9932083423
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 10368187903
                    (.empty)
                    (.empty))))))
          (.node 12884901881
            (.node 12314441311
              (.node 11457623647
                (.node 10737627253
                  (.node 10595501743
                    (.node 10368306271
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 11450454013
                    (.node 11450453983
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 11988269053
                  (.node 11894610703
                    (.node 11540594437
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 12312961567
                    (.node 12218269663
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 12883309567
                (.node 12784238591
                  (.node 12408334591
                    (.node 12314452321
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 12883263487
                    (.node 12883259383
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 12884800127
                  (.node 12884800111
                    (.node 12884800063
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 12884865023
                    (.node 12884803367
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 17043505663
              (.node 14238482431
                (.node 13821067607
                  (.node 13716357631
                    (.node 13343817727
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 14236820341
                    (.node 13824425983
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 14898167807
                  (.node 14896268671
                    (.node 14863944191
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 16106444447
                    (.node 15982538647
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 17175687167
                (.node 17045521153
                  (.node 17045517343
                    (.node 17043554431
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 17175680831
                    (.node 17175680503
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 17179737823
                  (.node 17177673727
                    (.node 17177640967
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 17179738111
                    (.empty)
                    (.empty))))))))
      (.node 118253600767
        (.node 49257518623
          (.node 29792527823
            (.node 25565331641
              (.node 20015624191
                (.node 19818516727
                  (.node 19706552407
                    (.node 18471691327
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 19859380591
                    (.node 19818594247
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 22900915711
                  (.node 22900903933
                    (.node 20736524287
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 25565317423
                    (.node 23078404357
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 26479138303
                (.node 25766518783
                  (.node 25568477177
                    (.node 25565331647
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 25769601023
                    (.node 25766633471
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 28477145533
                  (.node 28254748597
                    (.node 26687635423
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 29727888383
                    (.node 28477227007
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 36943428607
              (.node 34355412991
                (.node 32830609633
                  (.node 31968833023
                    (.node 29796269311
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 34355281951
                    (.node 34351361663
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 36654808831
                  (.node 34621620223
                    (.node 34359670783
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 36943347421
                    (.node 36938867087
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 39728144383
                (.node 39637220641
                  (.node 39637188511
                    (.node 36943429631
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 39723446143
                    (.node 39723444223
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 45830319217
                  (.node 42381732857
                    (.node 39728369341
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 47953076221
                    (.node 46162509823
                      (.empty)
                      (.empty))
                    (.empty))))))
          (.node 68719345663
            (.node 51539492863
              (.node 51533242363
                (.node 49633338367
                  (.node 49257809287
                    (.node 49257765247
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 51533053951
                    (.node 51136552031
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 51539202031
                  (.node 51533266943
                    (.node 51533266937
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 51539213471
                    (.node 51539202047
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 56953929727
                (.node 54865430527
                  (.node 53375270911
                    (.node 51539607527
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 55719579647
                    (.node 55719579263
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 59592671101
                  (.node 59585055643
                    (.node 59126800351
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 68710563871
                    (.node 65661185503
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 95906168431
              (.node 79274377183
                (.node 73877728303
                  (.node 69243676687
                    (.node 69243610651
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 79274376991
                    (.node 79274369023
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 82946097151
                  (.node 79447081981
                    (.node 79437008257
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 92324843551
                    (.node 85420031491
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 106505579281
                (.node 98515624447
                  (.node 98503692541
                    (.node 95906168447
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 103079215103
                    (.node 103066533887
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 110594883583
                  (.node 110568540847
                    (.node 106750803967
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 111439159291
                    (.empty)
                    (.empty)))))))
        (.node 476740308991
          (.node 206156808191
            (.node 158548754173
              (.node 137421914143
                (.node 137405497331
                  (.node 127875334141
                    (.node 119185077247
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 137421651967
                    (.node 137405497343
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 147772551461
                  (.node 137438953471
                    (.node 137437642753
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 158529504967
                    (.node 148585544671
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 184649676097
                (.node 158913477367
                  (.node 158913335221
                    (.node 158912574871
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 160124993023
                    (.node 158913789877
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 197007570943
                  (.node 195491790847
                    (.node 191788711423
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 206132953087
                    (.node 204547817423
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 317097507967
              (.node 255750668287
                (.node 227817163537
                  (.node 227787692113
                    (.node 213501083647
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 238370684413
                    (.node 238370684407
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 274875736063
                  (.node 274810994663
                    (.node 262644882943
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 297171091453
                    (.node 274877120383
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 390933616981
                (.node 366414462943
                  (.node 317827579903
                    (.node 317788479487
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 383624673791
                    (.node 366414659581
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 409095110653
                  (.node 394014770047
                    (.node 390980598727
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 412264300543
                    (.empty)
                    (.empty))))))
          (.node 1271300278111
            (.node 818087223427
              (.node 635653340887
                (.node 549751611391
                  (.node 511501336447
                    (.node 511501328383
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 635576655871
                    (.node 629236218823
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 767249347583
                  (.node 767249347453
                    (.node 732828925951
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 788029164541
                    (.node 781967163391
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 1090787483647
                (.node 824627232511
                  (.node 824531877823
                    (.node 818190221311
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 985168238401
                    (.node 824631885823
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 1268390031871
                  (.node 1188684357373
                    (.node 1099371118591
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 1270997009707
                    (.node 1268390034943
                      (.empty)
                      (.empty))
                    (.empty)))))
            (.node 2931317276413
              (.node 1892057612287
                (.node 1477197408781
                  (.node 1465657851871
                    (.node 1271307819007
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 1708008669181
                    (.node 1563734467927
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 2199023255551
                  (.node 2198746431487
                    (.node 2045998260223
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 2542615637983
                    (.node 2542306623487
                      (.empty)
                      (.empty))
                    (.empty))))
              (.node 6254937871711
                (.node 4754737429501
                  (.node 4398012891133
                    (.node 3416017334263
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 5862634553311
                    (.node 5073560127487
                      (.empty)
                      (.empty))
                    (.empty)))
                (.node 20294240509951
                  (.node 9509474859007
                    (.node 8796093022207
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 50045800019143
                    (.empty)
                    (.empty)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verifiedComposites_valid : verifiedComposites.valid = true := by decide +kernel

end OMA.FiveLargeRootFrontier

namespace OMA.FiveLargeRootFrontier.Special4

/-- The fixed source already supplies 61. The ordinary support after removing
the large binary prime has at most four shifted factors of three. -/
def cutCfg : Cfg where
  cap := 4
  keep := fun c => c != 61
  reject := fun _ _ => false

local instance : Cfg := cutCfg

def xInitial : List ℕ := [61, 37, 31, 23, 19, 13, 11, 7, 5]
def yInitial : List ℕ := [3, 17, 73]
def required : List ℕ := [43, 367, 5503]

def x11 : List ℕ := [73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

theorem d11 {m : ℕ} {P : Finset ℕ} (_ : Ctx P m) (req : ∀ q∈required,q∈P) : St P x11 yInitial 147 → False := by
  intro st
  exact (st.2.2.1 73 (by decide)) (st.1 73 (by decide))

def x20853 : List ℕ := [3181, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

theorem d20853 {m : ℕ} {P : Finset ℕ} (_ : Ctx P m) (req : ∀ q∈required,q∈P) : St P x20853 yInitial 101793 → False := by
  intro st
  exact (by decide : 5503 ∉ x20853) (st.2.2.2 5503 (req 5503 (by decide)) (by decide))

def x22247 : List ℕ := [7621, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c22247 : memoMulti verifiedComposites [] yInitial required 1000 x22247 121937 (opens x22247) (succProd x22247) x22247.prod = true := by decide +kernel

theorem d22247 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x22247 yInitial 121937 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c22247

def x24232 : List ℕ := [131071, 108631, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c24232 : memoMulti verifiedComposites [] yInitial required 1000 x24232 524285 (opens x24232) (succProd x24232) x24232.prod = true := by decide +kernel

theorem d24232 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x24232 yInitial 524285 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c24232

def x24223 : List ℕ := [108631, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c24223 : memoMulti verifiedComposites [(x24232,524285)] yInitial required 1000 x24223 108632 (opens x24223) (succProd x24223) x24223.prod = true := by decide +kernel

theorem d24223 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x24223 yInitial 108632 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d24232 C req) _ _ _ c24223

def x26681 : List ℕ := [131071, 121951, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c26681 : memoMulti verifiedComposites [] yInitial required 1000 x26681 524285 (opens x26681) (succProd x26681) x26681.prod = true := by decide +kernel

theorem d26681 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x26681 yInitial 524285 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c26681

def x28266 : List ℕ := [121951, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c28266 : memoMulti verifiedComposites [] yInitial required 1000 x28266 243903 (opens x28266) (succProd x28266) x28266.prod = true := by decide +kernel

theorem d28266 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x28266 yInitial 243903 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c28266

def x29172 : List ℕ := [524287, 132071, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c29172 : memoMulti verifiedComposites [] yInitial required 1000 x29172 524288 (opens x29172) (succProd x29172) x29172.prod = true := by decide +kernel

theorem d29172 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x29172 yInitial 524288 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c29172

def x31368 : List ℕ := [195071, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c31368 : memoMulti verifiedComposites [] yInitial required 1000 x31368 390143 (opens x31368) (succProd x31368) x31368.prod = true := by decide +kernel

theorem d31368 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x31368 yInitial 390143 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c31368

def x33254 : List ℕ := [1048573, 524287, 196583, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c33254 : memoMulti verifiedComposites [] yInitial required 1000 x33254 1048574 (opens x33254) (succProd x33254) x33254.prod = true := by decide +kernel

theorem d33254 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x33254 yInitial 1048574 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c33254

def x32487 : List ℕ := [196583, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c32487 : memoMulti verifiedComposites [(x33254,1048574)] yInitial required 1000 x32487 196584 (opens x32487) (succProd x32487) x32487.prod = true := by decide +kernel

theorem d32487 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x32487 yInitial 196584 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d33254 C req) _ _ _ c32487

def x34781 : List ℕ := [16777183, 524287, 262111, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c34781 : memoMulti verifiedComposites [] yInitial required 1000 x34781 16777184 (opens x34781) (succProd x34781) x34781.prod = true := by decide +kernel

theorem d34781 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x34781 yInitial 16777184 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c34781

def x34501 : List ℕ := [262111, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c34501 : memoMulti verifiedComposites [(x34781,16777184)] yInitial required 1000 x34501 524223 (opens x34501) (succProd x34501) x34501.prod = true := by decide +kernel

theorem d34501 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x34501 yInitial 524223 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d34781 C req) _ _ _ c34501

def x36591 : List ℕ := [1048447, 524287, 372871, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c36591 : memoMulti verifiedComposites [] yInitial required 1000 x36591 4193789 (opens x36591) (succProd x36591) x36591.prod = true := by decide +kernel

theorem d36591 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x36591 yInitial 4193789 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c36591

def x36156 : List ℕ := [372871, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c36156 : memoMulti verifiedComposites [(x36591,4193789)] yInitial required 1000 x36156 372872 (opens x36156) (succProd x36156) x36156.prod = true := by decide +kernel

theorem d36156 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x36156 yInitial 372872 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d36591 C req) _ _ _ c36156

def x38042 : List ℕ := [1048447, 524287, 407221, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c38042 : memoMulti verifiedComposites [] yInitial required 1000 x38042 1048448 (opens x38042) (succProd x38042) x38042.prod = true := by decide +kernel

theorem d38042 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x38042 yInitial 1048448 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c38042

def x39963 : List ℕ := [1048573, 1048447, 524287, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c39963 : memoMulti verifiedComposites [] yInitial required 1000 x39963 1048574 (opens x39963) (succProd x39963) x39963.prod = true := by decide +kernel

theorem d39963 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x39963 yInitial 1048574 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c39963

def x39164 : List ℕ := [524287, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c39164 : memoMulti verifiedComposites [(x39963,1048574)] yInitial required 1000 x39164 524288 (opens x39164) (succProd x39164) x39164.prod = true := by decide +kernel

theorem d39164 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x39164 yInitial 524288 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d39963 C req) _ _ _ c39164

def x34239 : List ℕ := [210943, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c34239 : memoMulti verifiedComposites [(x34501,524223), (x36156,372872), (x38042,1048448), (x39164,524288)] yInitial required 1000 x34239 210944 (opens x34239) (succProd x34239) x34239.prod = true := by decide +kernel

theorem d34239 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x34239 yInitial 210944 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d34501 C req
    · exact d36156 C req
    · exact d38042 C req
    · exact d39164 C req) _ _ _ c34239

def x41713 : List ℕ := [524287, 524221, 372871, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c41713 : memoMulti verifiedComposites [] yInitial required 1000 x41713 2097149 (opens x41713) (succProd x41713) x41713.prod = true := by decide +kernel

theorem d41713 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x41713 yInitial 2097149 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c41713

def x41459 : List ℕ := [372871, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c41459 : memoMulti verifiedComposites [(x41713,2097149)] yInitial required 1000 x41459 372872 (opens x41459) (succProd x41459) x41459.prod = true := by decide +kernel

theorem d41459 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x41459 yInitial 372872 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d41713 C req) _ _ _ c41459

def x44169 : List ℕ := [524287, 407221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c44169 : memoMulti verifiedComposites [] yInitial required 1000 x44169 524288 (opens x44169) (succProd x44169) x44169.prod = true := by decide +kernel

theorem d44169 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x44169 yInitial 524288 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c44169

def x45354 : List ℕ := [786431, 524287, 524221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c45354 : memoMulti verifiedComposites [] yInitial required 1000 x45354 786432 (opens x45354) (succProd x45354) x45354.prod = true := by decide +kernel

theorem d45354 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x45354 yInitial 786432 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c45354

def x46145 : List ℕ := [1397761, 1209631, 1048573, 524287, 524221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c46145 : memoMulti verifiedComposites [] yInitial required 1000 x46145 1397762 (opens x46145) (succProd x46145) x46145.prod = true := by decide +kernel

theorem d46145 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x46145 yInitial 1397762 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c46145

def x45066 : List ℕ := [524287, 524221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c45066 : memoMulti verifiedComposites [(x45354,786432), (x46145,1397762)] yInitial required 1000 x45066 524288 (opens x45066) (succProd x45066) x45066.prod = true := by decide +kernel

theorem d45066 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x45066 yInitial 524288 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d45354 C req
    · exact d46145 C req) _ _ _ c45066

def x47683 : List ℕ := [262111, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c47683 : memoMulti verifiedComposites [] yInitial required 1000 x47683 524223 (opens x47683) (succProd x47683) x47683.prod = true := by decide +kernel

theorem d47683 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x47683 yInitial 524223 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c47683

def x41458 : List ℕ := [262111, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c41458 : memoMulti verifiedComposites [(x41459,372872), (x44169,524288), (x45066,524288), (x47683,524223)] yInitial required 1000 x41458 262112 (opens x41458) (succProd x41458) x41458.prod = true := by decide +kernel

theorem d41458 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x41458 yInitial 262112 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d41459 C req
    · exact d44169 C req
    · exact d45066 C req
    · exact d47683 C req) _ _ _ c41458

def x48415 : List ℕ := [745741, 524287, 407221, 372871, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c48415 : memoMulti verifiedComposites [] yInitial required 1000 x48415 745742 (opens x48415) (succProd x48415) x48415.prod = true := by decide +kernel

theorem d48415 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x48415 yInitial 745742 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c48415

def x48412 : List ℕ := [372871, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c48412 : memoMulti verifiedComposites [(x48415,745742)] yInitial required 1000 x48412 372872 (opens x48412) (succProd x48412) x48412.prod = true := by decide +kernel

theorem d48412 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x48412 yInitial 372872 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d48415 C req) _ _ _ c48412

def x48411 : List ℕ := [131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c48411 : memoMulti verifiedComposites [(x48412,372872)] yInitial required 1000 x48411 262143 (opens x48411) (succProd x48411) x48411.prod = true := by decide +kernel

theorem d48411 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x48411 yInitial 262143 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d48412 C req) _ _ _ c48411

def x29122 : List ℕ := [131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c29122 : memoMulti verifiedComposites [(x29172,524288), (x31368,390143), (x32487,196584), (x34239,210944), (x41458,262112), (x48411,262143)] yInitial required 1000 x29122 131072 (opens x29122) (succProd x29122) x29122.prod = true := by decide +kernel

theorem d29122 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x29122 yInitial 131072 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d29172 C req
    · exact d31368 C req
    · exact d32487 C req
    · exact d34239 C req
    · exact d41458 C req
    · exact d48411 C req) _ _ _ c29122

def x52190 : List ℕ := [210943, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c52190 : memoMulti verifiedComposites [] yInitial required 1000 x52190 210944 (opens x52190) (succProd x52190) x52190.prod = true := by decide +kernel

theorem d52190 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x52190 yInitial 210944 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c52190

def x29121 : List ℕ := [8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c29121 : memoMulti verifiedComposites [(x29122,131072), (x52190,210944)] yInitial required 1000 x29121 131057 (opens x29121) (succProd x29121) x29121.prod = true := by decide +kernel

theorem d29121 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x29121 yInitial 131057 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d29122 C req
    · exact d52190 C req) _ _ _ c29121

def x23081 : List ℕ := [8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c23081 : memoMulti verifiedComposites [(x24223,108632), (x26681,524285), (x28266,243903), (x29121,131057)] yInitial required 1000 x23081 65529 (opens x23081) (succProd x23081) x23081.prod = true := by decide +kernel

theorem d23081 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x23081 yInitial 65529 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d24223 C req
    · exact d26681 C req
    · exact d28266 C req
    · exact d29121 C req) _ _ _ c23081

def x54953 : List ℕ := [75181, 37591, 11743, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c54953 : memoMulti verifiedComposites [] yInitial required 1000 x54953 75182 (opens x54953) (succProd x54953) x54953.prod = true := by decide +kernel

theorem d54953 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x54953 yInitial 75182 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c54953

def x54409 : List ℕ := [11743, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c54409 : memoMulti verifiedComposites [(x54953,75182)] yInitial required 1000 x54409 23487 (opens x54409) (succProd x54409) x54409.prod = true := by decide +kernel

theorem d54409 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x54409 yInitial 23487 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d54953 C req) _ _ _ c54409

def x22235 : List ℕ := [5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c22235 : memoMulti verifiedComposites [(x22247,121937), (x23081,65529), (x54409,23487)] yInitial required 1000 x22235 5504 (opens x22235) (succProd x22235) x22235.prod = true := by decide +kernel

theorem d22235 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (req : ∀ q∈required,q∈P) : St P x22235 yInitial 5504 → False :=
  memoMulti_chunk C verifiedComposites verifiedComposites_valid _ yInitial required req (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d22247 C req
    · exact d23081 C req
    · exact d54409 C req) _ _ _ c22235

def x56569 : List ℕ := [367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

theorem d56569 {m : ℕ} {P : Finset ℕ} (_ : Ctx P m) (req : ∀ q∈required,q∈P) : St P x56569 yInitial 5873 → False := by
  intro st
  exact (by decide : 5503 ∉ x56569) (st.2.2.2 5503 (req 5503 (by decide)) (by decide))

def x106778 : List ℕ := [3181, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

theorem d106778 {m : ℕ} {P : Finset ℕ} (_ : Ctx P m) (req : ∀ q∈required,q∈P) : St P x106778 yInitial 12725 → False := by
  intro st
  exact (by decide : 367 ∉ x106778) (st.2.2.2 367 (req 367 (by decide)) (by decide))

def x107633 : List ℕ := [8191, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

theorem d107633 {m : ℕ} {P : Finset ℕ} (_ : Ctx P m) (req : ∀ q∈required,q∈P) : St P x107633 yInitial 8192 → False := by
  intro st
  exact (by decide : 367 ∉ x107633) (st.2.2.2 367 (req 367 (by decide)) (by decide))

def x120445 : List ℕ := [18793, 13183, 9397, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

theorem d120445 {m : ℕ} {P : Finset ℕ} (_ : Ctx P m) (req : ∀ q∈required,q∈P) : St P x120445 yInitial 75173 → False := by
  intro st
  exact (by decide : 367 ∉ x120445) (st.2.2.2 367 (req 367 (by decide)) (by decide))

def x121576 : List ℕ := [8191, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

theorem d121576 {m : ℕ} {P : Finset ℕ} (_ : Ctx P m) (req : ∀ q∈required,q∈P) : St P x121576 yInitial 8192 → False := by
  intro st
  exact (by decide : 367 ∉ x121576) (st.2.2.2 367 (req 367 (by decide)) (by decide))

def x125123 : List ℕ := [127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

theorem d125123 {m : ℕ} {P : Finset ℕ} (_ : Ctx P m) (req : ∀ q∈required,q∈P) : St P x125123 yInitial 509 → False := by
  intro st
  exact (by decide : 367 ∉ x125123) (st.2.2.2 367 (req 367 (by decide)) (by decide))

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
  exact (st.2.2.1 73 (by decide)) (st.1 73 (by decide))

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

end OMA.FiveLargeRootFrontier.Special4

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
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3_H1_R1_H2_R1.H4 := by
  let _ : Cfg := Special4.cutCfg
  refine ⟨0, ?_⟩
  intro n hn hu he h33 n17 known witness h37 h43 h73 h367 h5503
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
  have n73T : 73∉T := fun h => h73 ((memOrd 73 (by decide) (by decide) (by decide)).mp
      (Finset.mem_of_mem_erase h))
  have exc : ∀y∈Special4.yInitial,y∉T := by simp [Special4.yInitial,n3T,n17T,n73T]
  have required : ∀ q∈Special4.required,q∈T := by
    intro q mem
    simp only [Special4.required,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact embed (by decide) h43
    · exact embed (by decide) h367
    · exact embed (by decide) h5503
  exact (Special4.certified ctx required
    (initial_state hpT exc base (embed (q:=37) (by decide) h37) (by decide) (by decide))).elim
