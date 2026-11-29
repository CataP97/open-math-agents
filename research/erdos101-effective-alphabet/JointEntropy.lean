import EntropyToForm

/-! The strict case of the finite entropy inequality for pair projections. -/
namespace Erdos101FiniteAlphabet

open Finset Real Erdos101Entropy

private theorem log_score {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (support : 0 < p → 0 < q) :
    p * (log q - log p) ≤ q - p ∧
      (p ≠ q → p * (log q - log p) < q - p) := by
  by_cases equal : p = q
  · subst q
    simp
  obtain zero | positive := hp.eq_or_lt
  · have qpos : 0 < q := lt_of_le_of_ne hq (by intro h; exact equal (zero.symm.trans h))
    rw [← zero]
    simp [qpos, qpos.le]
  have qpos := support positive
  have ratio : q / p ≠ 1 := by
    intro eq
    have rhs := (div_eq_iff positive.ne').mp eq
    exact equal (by linarith only [rhs])
  have strict := mul_lt_mul_of_pos_left
    (log_lt_sub_one_of_pos (div_pos qpos positive) ratio) positive
  rw [log_div qpos.ne' positive.ne',
    show p * (q / p - 1) = q - p by field_simp [positive.ne']] at strict
  exact ⟨strict.le, fun _ => strict⟩

private theorem finite_gibbs {X : Type*} [Fintype X] (p q : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (ptotal : ∑ x, p x = 1) (qtotal : ∑ x, q x = 1)
    (support : ∀ x, 0 < p x → 0 < q x) :
    (∑ x, p x * (log (q x) - log (p x))) ≤ 0 ∧
      (p ≠ q → (∑ x, p x * (log (q x) - log (p x))) < 0) := by
  have point (x : X) := log_score (hp x) (hq x) (support x)
  constructor
  · have bound := Finset.sum_le_sum (s := Finset.univ) (fun x _ => (point x).1)
    simpa [Finset.sum_sub_distrib, ptotal, qtotal] using bound
  · intro neq
    have witness : ∃ x, p x ≠ q x := by
      by_contra! eq
      exact neq (funext eq)
    obtain ⟨x, hx⟩ := witness
    have strict := Finset.sum_lt_sum (s := Finset.univ) (fun y _ => (point y).1)
      ⟨x, Finset.mem_univ x, (point x).2 hx⟩
    simpa [Finset.sum_sub_distrib, ptotal, qtotal] using strict

private theorem log_score_quarter_deficit {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (small : p ≤ q / 4) :
    q / 4 ≤ q - p - p * (log q - log p) := by
  obtain zero | positive := hp.eq_or_lt
  · rw [← zero]
    simp only [zero_mul, sub_zero]
    linarith
  have qp : 0 < q := by linarith
  have four : 0 < (4 : ℝ) := by norm_num
  have logtwo := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have logfour : log (4 : ℝ) ≤ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith only [logtwo]
  have split : log q - log p = log (q / (4*p)) + log 4 := by
    rw [log_div qp.ne' (mul_ne_zero four.ne' positive.ne'), log_mul four.ne' positive.ne']
    ring
  have score := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos qp (mul_pos four positive))) hp
  rw [show p * (q / (4 * p) - 1) = q / 4 - p by field_simp [positive.ne']] at score
  have hfour := mul_le_mul_of_nonneg_left logfour hp
  rw [split, mul_add]
  linarith only [score, hfour, small]

private theorem finite_gibbs_quarter_deficit {X : Type*} [Fintype X] (p q : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (ptotal : ∑ x, p x = 1) (qtotal : ∑ x, q x = 1)
    (support : ∀ x, 0 < p x → 0 < q x) {x : X} (rare : p x ≤ q x / 4) :
    q x / 4 ≤ -(∑ y, p y * (log (q y) - log (p y))) := by
  classical
  let gap (y : X) := q y - p y - p y * (log (q y) - log (p y))
  have hn (y : X) : 0 ≤ gap y :=
    sub_nonneg.mpr (log_score (hp y) (hq y) (support y)).1
  calc
    _ ≤ gap x := log_score_quarter_deficit (hp x) (hq x) rare
    _ ≤ ∑ y, gap y := Finset.single_le_sum (fun y _ => hn y) (Finset.mem_univ x)
    _ = _ := by simp only [gap, Finset.sum_sub_distrib, ptotal, qtotal, sub_self, zero_sub]

theorem push_at_least {E A : Type*} [Fintype E] [DecidableEq A]
    (f : E → A) (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) (e : E) :
    p e ≤ push f p (f e) := by
  classical
  unfold push
  have bound := Finset.single_le_sum (s := Finset.univ)
    (f := fun d => if f d = f e then p d else 0)
    (fun d _ => by split <;> simp [hp]) (Finset.mem_univ e)
  simpa using bound

theorem push_at_of_injective {E A : Type*} [Fintype E] [DecidableEq A]
    (f : E → A) (inj : Function.Injective f) (p : E → ℝ) (e : E) :
    push f p (f e) = p e := by
  classical
  unfold push
  simp [inj.eq_iff]

private theorem push_mono_fiber {E A B : Type*} [Fintype E] [DecidableEq A] [DecidableEq B]
    (f : E → A) (g : E → B) (p : E → ℝ) (hp : ∀ e, 0 ≤ p e)
    {x : A} {y : B} (covers : ∀ e, f e = x → g e = y) :
    push f p x ≤ push g p y := by
  unfold push
  apply Finset.sum_le_sum
  intro e _
  by_cases same : f e = x
  · rw [if_pos same, if_pos (covers e same)]
  · rw [if_neg same]
    split <;> simp [hp]

theorem quantitative_pair_entropy {E A : Type*} [Fintype E] [Fintype A] [DecidableEq A]
    (f g : E → A) (injective : Function.Injective (fun e => (f e, g e)))
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) (total : ∑ e, p e = 1) :
    entropy p ≤ entropy (push f p) + entropy (push g p) ∧
      (entropy p = entropy (push f p) + entropy (push g p) →
        ∀ a b, push (fun e => (f e, g e)) p (a,b) = push f p a * push g p b) ∧
      (∀ a b, push (fun e => (f e, g e)) p (a,b) ≤ (push f p a * push g p b) / 4 →
        (push f p a * push g p b) / 4 ≤ entropy (push f p) + entropy (push g p) - entropy p) := by
  classical
  let symbol (e : E) := (f e, g e)
  let l := push f p
  let r := push g p
  let j := push symbol p
  let q (a : A × A) := l a.1 * r a.2
  have hl := push_nonneg f p hp
  have hr := push_nonneg g p hp
  have jt : ∑ x, j x = 1 := (push_total symbol p).trans total
  have lt : ∑ x, l x = 1 := (push_total f p).trans total
  have rt : ∑ x, r x = 1 := (push_total g p).trans total
  have qt : ∑ x, q x = 1 := by
    unfold q
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, rt, mul_one, lt]
  have qpos (x : A × A) (h : 0 < j x) : 0 < q x := by
    apply mul_pos
    · exact h.trans_le (push_mono_fiber symbol f p hp (fun e eq => congrArg Prod.fst eq))
    · exact h.trans_le (push_mono_fiber symbol g p hp (fun e eq => congrArg Prod.snd eq))
  have score : (∑ x, j x * (log (q x) - log (j x))) =
      entropy p - (entropy l + entropy r) := by
    calc
      _ = ∑ e, p e * (log (q (symbol e)) - log (j (symbol e))) :=
        push_weight symbol p (fun x => log (q x) - log (j x))
      _ = (∑ e, p e * log (l (f e))) + (∑ e, p e * log (r (g e))) -
          (∑ e, p e * log (p e)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro e _
        by_cases zero : p e = 0
        · simp [zero]
        have ep : 0 < p e := lt_of_le_of_ne (hp e) (fun eq => zero eq.symm)
        have lp := ep.trans_le (push_at_least f p hp e)
        have rp := ep.trans_le (push_at_least g p hp e)
        rw [show j (symbol e) = p e from push_at_of_injective symbol injective p e]
        change p e * (log (l (f e) * r (g e)) - log (p e)) =
          p e * log (l (f e)) + p e * log (r (g e)) - p e * log (p e)
        rw [log_mul lp.ne' rp.ne']
        ring
      _ = _ := by
        rw [← push_weight f p (fun x => log (l x)), ← push_weight g p (fun x => log (r x))]
        unfold entropy
        ring
  have jq := push_nonneg symbol p hp
  have qp (x : A × A) := mul_nonneg (hl x.1) (hr x.2)
  have compare := finite_gibbs j q jq qp jt qt qpos
  rw [score] at compare
  refine ⟨sub_nonpos.mp compare.1, ?_, ?_⟩
  · intro equal a b
    have functions : j = q := by
      by_contra different
      have strict := compare.2 different
      exact (sub_neg.mp strict).ne equal
    exact congrFun functions (a,b)
  · intro a b rare
    have lower := finite_gibbs_quarter_deficit j q jq qp jt qt qpos (x := (a,b)) rare
    rw [score] at lower
    change q (a,b) / 4 ≤ entropy l + entropy r - entropy p
    linarith only [lower]

theorem pair_entropy {E A : Type*} [Fintype E] [Fintype A] [DecidableEq A]
    (f g : E → A) (injective : Function.Injective (fun e => (f e, g e)))
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) (total : ∑ e, p e = 1) :
    entropy p ≤ entropy (push f p) + entropy (push g p) ∧
      (entropy p = entropy (push f p) + entropy (push g p) →
        ∀ a b, push (fun e => (f e, g e)) p (a,b) = push f p a * push g p b) := by
  have bound := quantitative_pair_entropy f g injective p hp total
  exact ⟨bound.1, bound.2.1⟩

end Erdos101FiniteAlphabet

#print axioms Erdos101FiniteAlphabet.pair_entropy

#print axioms Erdos101FiniteAlphabet.quantitative_pair_entropy
