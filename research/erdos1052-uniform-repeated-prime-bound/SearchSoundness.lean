import KernelCertificate

/-! The finite search covers all prime successor steps with the
derived cutoff. -/

namespace Erdos1052KernelBound

private theorem modExp_lt {a M fuel e : ℕ} (hM : 0 < M) : modExp a M fuel e < M := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hM
  | succ fuel =>
    unfold modExp
    split <;> exact Nat.mod_lt _ hM

theorem modExp_spec (a M : ℕ) :
    ∀ fuel e : ℕ, e < 2 ^ fuel → (a : ZMod M) ^ e = (modExp a M fuel e : ℕ) := by
  intro fuel
  induction fuel with
  | zero =>
    intro e h
    have hz : e = 0 := by simpa only [pow_zero, Nat.lt_one_iff] using h
    subst e
    simp [modExp, ZMod.natCast_mod]
  | succ fuel ih =>
    intro e h
    by_cases he : e = 0
    · subst e
      simp [modExp, ZMod.natCast_mod]
    have half : e / 2 < 2 ^ fuel :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [pow_succ] using h)
    have parity : e % 2 = 0 ∨ e % 2 = 1 := by omega
    have last : (a : ZMod M) ^ (e % 2) =
        ((if e % 2 = 0 then 1 else a : ℕ) : ZMod M) := by
      rcases parity with hzero | hodd
      · simp [hzero]
      · simp [hodd]
    calc
      (a : ZMod M) ^ e =
          ((a : ZMod M) ^ (e / 2) * (a : ZMod M) ^ (e / 2)) * (a : ZMod M) ^ (e % 2) := by
        rw [← pow_add, ← pow_add, show e / 2 + e / 2 + e % 2 = e by omega]
      _ = _ := by
        rw [ih _ half, last, modExp, if_neg he, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul]

theorem prime_passes {p : ℕ} (hp : p.Prime) (hsize : p < scale) : possiblePrime p = true := by
  unfold possiblePrime
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro d hd
    by_cases h : p ≤ d
    · exact Or.inl h
    · right
      intro hz
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hz
      have := (Nat.dvd_prime hp).mp hdvd
      have hd1 : 1 < d := by
        simp [smallFactors] at hd
        omega
      omega
  · intro a ha
    by_cases h : p ≤ a
    · exact Or.inl h
    · right
      have ha0 : 0 < a := by simp [fermatBases] at ha; omega
      have haP : a < p := by omega
      have no : ¬ p ∣ a := fun hd => (not_le_of_gt haP) (Nat.le_of_dvd ha0 hd)
      let : Fact p.Prime := ⟨hp⟩
      have nz : (a : ZMod p) ≠ 0 := fun hzero => no ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
      have upper : p - 1 < 2 ^ 40 :=
        (Nat.sub_le p 1).trans_lt (hsize.trans_le (by decide))
      have modEq := (modExp_spec a p 40 (p-1) upper).symm.trans
        (ZMod.pow_card_sub_one_eq_one nz)
      have hc := (ZMod.natCast_eq_natCast_iff' (modExp a p 40 (p-1)) 1 p).mp
        (by simpa only [Nat.cast_one] using modEq)
      rw [Nat.mod_eq_of_lt (modExp_lt hp.pos), Nat.mod_eq_of_lt hp.one_lt] at hc
      exact hc

theorem all_choices {l picked : List ℕ} (h : picked.Sublist l) : picked ∈ choices l := by
  induction h with
  | slnil => simp [choices]
  | cons a h ih => exact List.mem_append_left _ ih
  | cons_cons a h ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩)

private def emitted (base index : ℕ) : ℕ := 2 ^ index * (base+1) - 1

private theorem emitted_step (base i : ℕ) : emitted (2 * base + 1) i = emitted base (i+1) := by
  unfold emitted
  rw [pow_succ]
  congr 1
  ring

private theorem base_le_emitted (base i : ℕ) : base ≤ emitted base i := by
  have h : 1 ≤ (2 : ℕ) ^ i := Nat.succ_le_of_lt (by positivity)
  have h' := Nat.mul_le_mul_right (base+1) h
  simp only [one_mul] at h'
  unfold emitted
  omega

private theorem candidate_present {s : PrefixState} {picked : List ℕ} {U p : ℕ}
    (pmin : s.nextMin ≤ p) (pmax : p ≤ U) (pass : possiblePrime p = true) :
    ∀ i fuel base : ℕ, i < fuel → p = emitted base i →
      extend s picked p ∈ candidatesFor s picked U fuel base := by
  intro i
  induction i with
  | zero =>
    intro fuel base hf he
    cases fuel with
    | zero => omega
    | succ fuel =>
      have Eq : p = base := by simpa [emitted] using he
      rw [Eq] at pmin pmax pass ⊢
      have ok : ¬ U < base := not_lt_of_ge pmax
      simp [candidatesFor, ok, pmin, pass]
  | succ i ih =>
    intro fuel base hf he
    cases fuel with
    | zero => omega
    | succ fuel =>
      have bU : ¬ U < base := not_lt_of_ge ((base_le_emitted base (i+1)).trans (he ▸ pmax))
      have keep := ih fuel (2*base+1) (by omega) (by rw [emitted_step, he])
      rw [candidatesFor, if_neg bU]
      split
      · exact List.mem_cons_of_mem _ keep
      · exact keep

theorem every_child_scanned {s : PrefixState} {picked : List ℕ} {p k : ℕ}
    (subset : picked.Sublist s.heads) (hprod : 0 < picked.prod)
    (hk : 1 ≤ k) (hp : p.Prime) (pmin : s.nextMin ≤ p) (pmax : p ≤ cutoff s)
    (capped : cutoff s < scale) (identity : p + 1 = 2 ^ k * picked.prod) :
    extend s picked p ∈ children s := by
  have pk : p < scale := pmax.trans_lt capped
  have kmax : k ≤ 39 := by
    by_contra! hlarge
    have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 40 ≤ k by omega)
    have hpw : (2 : ℕ) ^ k ≤ p+1 := by
      rw [identity]
      exact Nat.le_mul_of_pos_right _ hprod
    have contra := h.trans hpw
    have bound : scale < (2 : ℕ) ^ 40 := by decide
    omega
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  have base_eq : (2 * picked.prod - 1) + 1 = 2 * picked.prod := by omega
  have he : p = emitted (2 * picked.prod - 1) i := by
    unfold emitted
    rw [base_eq, show 2 ^ i * (2 * picked.prod) = 2 ^ (1 + i) * picked.prod by rw [pow_add]; ring]
    omega
  unfold children
  exact List.mem_flatMap.mpr ⟨picked, all_choices subset,
    candidate_present pmin pmax (prime_passes hp pk) i 39 _ (by omega) he⟩

/-- The checked finite tree contradicts any persistent family of compatible
states that must have a child when the residual gap is positive. -/
theorem no_compatible_initial (W : PrefixState → Prop)
    (no_overshoot : ∀ s, W s → s.numerator ≤ 2 * s.denominator)
    (continues : ∀ s, W s → 0 < gapNumerator s → cutoff s < scale →
      ∃ child ∈ children s, W child) :
    ¬ W initial := by
  have closed : ∀ depth s, closedSearch depth s = true → ¬ W s := by
    intro depth
    induction depth with
    | zero => simp [closedSearch]
    | succ depth ih =>
      intro s cert hW
      have not_over : ¬ 2 * s.denominator < s.numerator := not_lt_of_ge (no_overshoot s hW)
      by_cases guard : gapNumerator s = 0 ∨ scale ≤ cutoff s
      · simp [closedSearch, not_over, guard] at cert
      · have guards : gapNumerator s ≠ 0 ∧ cutoff s < scale := by omega
        obtain ⟨child, hm, hw⟩ := continues s hW (Nat.pos_of_ne_zero guards.1) guards.2
        have hc : (children s).all (closedSearch depth) = true := by
          simpa only [closedSearch, if_neg not_over, if_neg guard] using cert
        exact ih child (List.all_eq_true.mp hc child hm) hw
  exact closed 25 initial initial_certificate

#print axioms modExp_spec
#print axioms prime_passes
#print axioms every_child_scanned
#print axioms no_compatible_initial

end Erdos1052KernelBound
