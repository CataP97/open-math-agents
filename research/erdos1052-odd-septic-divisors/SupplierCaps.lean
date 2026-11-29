import AnchoredForest

/-! Explicit supplier bounds when the binary seed contains 19. -/

namespace SepticNine

open Finset

def fixedAnchors : Finset ℕ := {5,7,11,13,19,31,43,61,103,127}

def anchors (P : Finset ℕ) : Finset ℕ := fixedAnchors.filter fun p => p ∈ P

def supplierCap (P : Finset ℕ) : ℕ → ℚ
  | 7 => if 13 ∈ P then 1 else 21/20
  | 11 => if 43 ∈ P then 1 else 33/32
  | 13 => if 103 ∈ P then 1 else 91/90
  | 31 => if 61 ∈ P then 1 else 62/61
  | 43 => 129/128
  | 61 => 244/243
  | 103 => 309/308
  | 127 => 381/380
  | _ => 1

lemma anchors_subset (P : Finset ℕ) : anchors P ⊆ P :=
  fun _ hp => (mem_filter.mp hp).2

private lemma anchor_of_mem {P : Finset ℕ} {p : ℕ} (h : p ∈ P) (small : p ∈ fixedAnchors) :
    p ∈ anchors P := mem_filter.mpr ⟨small, h⟩

private lemma finite_supplier_floor {P : Finset ℕ} {p q limit : ℕ}
    (hp : p.Prime ∧ 3<p) (hq : q.Prime ∧ 3<q) (pP : p ∈ P) (pA : p ∉ anchors P)
    (dv : q ∣ p+1)
    (table : ∀ i : Fin (limit/(2*q)+1), 0 < i.val → (2*q*i.val-1).Prime →
      2*q*i.val-1 ∈ fixedAnchors) :
    limit ≤ p := by
  by_contra! h
  have two : 2 ∣ p+1 := by
    obtain ⟨m, hm⟩ := hp.1.odd_of_ne_two (by omega)
    exact ⟨m+1, by omega⟩
  have co := (Nat.coprime_primes Nat.prime_two hq.1).mpr (by omega)
  obtain ⟨i, hi⟩ := co.mul_dvd_of_dvd_of_dvd two dv
  have ip : 0 < i := by
    by_contra! bad
    have z : i = 0 := by omega
    rw [z, mul_zero] at hi
    omega
  have small : 2*q*i ≤ limit := by omega
  have keep : i ≤ limit/(2*q) :=
    (Nat.le_div_iff_mul_le (show 0 < 2*q by have := hq.2; omega)).mpr (by
      rw [Nat.mul_comm i]
      exact small)
  let j : Fin (limit/(2*q)+1) := ⟨i, by omega⟩
  have eq : 2*q*j.val-1 = p := by
    change 2*q*i-1 = p
    rw [← hi]
    simp
  have mem := table j ip (eq.symm ▸ hp.1)
  exact pA (anchor_of_mem pP (eq ▸ mem))

lemma supplier_cap_pos {P : Finset ℕ} {q : ℕ} (qA : q ∈ anchors P) : 1 ≤ supplierCap P q := by
  have h := (mem_filter.mp qA).1
  simp only [fixedAnchors, mem_insert, mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [supplierCap] <;> (try split_ifs) <;> norm_num

/-- The anchored suppliers already spent in the prefix cannot be paid twice. -/
lemma supplier_cap {P : Finset ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ 3<p) (ledger : Ledger P) (p19 : 19 ∈ P)
    (unspent19 : ∀ p ∈ P, ¬19 ∣ p+1)
    {q p : ℕ} (qA : q ∈ anchors P) (pT : p ∈ P \ anchors P) (dv : q ∣ p+1) :
    leafWeight p ≤ supplierCap P q := by
  obtain ⟨pP, pA⟩ := mem_sdiff.mp pT
  obtain ⟨hq, qP⟩ := mem_filter.mp qA
  have consumed {r s : ℕ} (rP : r ∈ P) (sP : s ∈ P) (sA : s ∈ fixedAnchors)
      (rd : r ∣ s+1) (rpd : r ∣ p+1) : False := by
    have eq := (label_facts ledger (pr r rP).1 (pr r rP).2).2 p pP s sP rpd rd
    exact pA (eq.symm ▸ anchor_of_mem sP sA)
  have floor {m : ℕ} (table : ∀ i : Fin (m/(2*q)+1), 0 < i.val → (2*q*i.val-1).Prime →
      2*q*i.val-1 ∈ fixedAnchors) : m ≤ p :=
    finite_supplier_floor (pr p pP) (pr q qP) pP pA dv table
  simp only [fixedAnchors, mem_insert, mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim (consumed qP p19 (by decide) (by decide) dv)
  · by_cases p13 : 13 ∈ P
    · exact False.elim (consumed qP p13 (by decide) (by decide) dv)
    · have low := floor (m := 41) (by decide +kernel)
      exact (B_anti (by decide) low).trans (by norm_num [supplierCap, p13])
  · by_cases p43 : 43 ∈ P
    · exact False.elim (consumed qP p43 (by decide) (by decide) dv)
    · have low := floor (m := 65) (by decide +kernel)
      exact (B_anti (by decide) low).trans (by norm_num [supplierCap, p43])
  · by_cases p103 : 103 ∈ P
    · exact False.elim (consumed qP p103 (by decide) (by decide) dv)
    · have low := floor (m := 181) (by decide +kernel)
      exact (B_anti (by decide) low).trans (by norm_num [supplierCap, p103])
  · exact False.elim (unspent19 p pP dv)
  · by_cases p61 : 61 ∈ P
    · exact False.elim (consumed qP p61 (by decide) (by decide) dv)
    · have low := floor (m := 123) (by decide +kernel)
      exact (B_anti (by decide) low).trans (by norm_num [supplierCap, p61])
  · have low := floor (m := 257) (by decide +kernel)
    exact (B_anti (by decide) low).trans (by norm_num [supplierCap])
  · have low := floor (m := 487) (by decide +kernel)
    exact (B_anti (by decide) low).trans (by norm_num [supplierCap])
  · have low := floor (m := 617) (by decide +kernel)
    exact (B_anti (by decide) low).trans (by norm_num [supplierCap])
  · have low := floor (m := 761) (by decide +kernel)
    exact (B_anti (by decide) low).trans (by norm_num [supplierCap])

/-- The four explicit paths and the fixed 5-to-19 path. -/
lemma anchor_product_cap {P : Finset ℕ} (ledger : Ledger P) (p5 : 5 ∈ P) (p19 : 19 ∈ P) :
    (∏ p ∈ anchors P, abundance p*supplierCap P p) ≤
      (24/19 : ℚ)*(96/77)*(256/243)*(96/95)*(if 11 ∈ P then 9/8 else 1) := by
  let f (p : ℕ) := if p ∈ P then abundance p*supplierCap P p else 1
  have down {p q : ℕ} (qp : q.Prime) (q3 : 3<q) (mem : p ∈ P) (dv : q ∣ p+1) : q ∈ P :=
    (label_facts ledger qp q3).1 p mem dv
  have seven : f 7*f 13*f 103 ≤ 96/77 := by
    by_cases h103 : 103 ∈ P
    · have h13 := down (q := 13) (by decide) (by decide) h103 (by decide)
      have h7 := down (q := 7) (by decide) (by decide) h13 (by decide)
      norm_num [f, abundance, supplierCap, h103, h13, h7]
    · by_cases h13 : 13 ∈ P
      · have h7 := down (q := 7) (by decide) (by decide) h13 (by decide)
        norm_num [f, abundance, supplierCap, h103, h13, h7]
      · by_cases h7 : 7 ∈ P <;> norm_num [f, abundance, supplierCap, h103, h13, h7]
  have thirty : f 31*f 61 ≤ 256/243 := by
    by_cases h61 : 61 ∈ P
    · have h31 := down (q := 31) (by decide) (by decide) h61 (by decide)
      norm_num [f, abundance, supplierCap, h61, h31]
    · by_cases h31 : 31 ∈ P <;> norm_num [f, abundance, supplierCap, h61, h31]
  have oneTwoSeven : f 127 ≤ 96/95 := by
    by_cases h127 : 127 ∈ P <;> norm_num [f, abundance, supplierCap, h127]
  have eleven : f 11*f 43 = if 11 ∈ P then 9/8 else 1 := by
    by_cases h43 : 43 ∈ P
    · have h11 := down (q := 11) (by decide) (by decide) h43 (by decide)
      norm_num [f, abundance, supplierCap, h43, h11]
    · by_cases h11 : 11 ∈ P <;> norm_num [f, abundance, supplierCap, h43, h11]
  have cap0 (p : ℕ) (hp : p ∈ fixedAnchors) : 0 ≤ f p := by
    by_cases h : p ∈ P
    · simp only [f, if_pos h]
      exact mul_nonneg (abundance_nonneg p)
        (zero_le_one.trans (supplier_cap_pos (anchor_of_mem h hp)))
    · simp [f, h]
  calc
    (∏ p ∈ anchors P, abundance p*supplierCap P p) = ∏ p ∈ fixedAnchors, f p := by
      rw [anchors, prod_filter]
    _ = (24/19 : ℚ)*(f 7*f 13*f 103)*(f 31*f 61)*(f 127)*(f 11*f 43) := by
      have five : f 5*f 19 = 24/19 := by norm_num [f, abundance, supplierCap, p5, p19]
      simp only [fixedAnchors]
      simp [prod_insert]
      rw [← five]
      ring
    _ ≤ _ := by
      rw [eleven]
      have he : (0 : ℚ) ≤ if 11 ∈ P then 9/8 else 1 := by split_ifs <;> norm_num
      apply mul_le_mul_of_nonneg_right _ he
      exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left seven (by norm_num)) thirty
          (mul_nonneg (cap0 31 (by decide)) (cap0 61 (by decide))) (by norm_num))
        oneTwoSeven (cap0 127 (by decide)) (by norm_num)

end SepticNine

#print axioms SepticNine.supplier_cap
#print axioms SepticNine.anchor_product_cap
