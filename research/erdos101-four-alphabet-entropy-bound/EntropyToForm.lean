import TensorBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Finite entropy duality for a nonnegative multilinear form. -/

namespace Erdos101Entropy

open scoped BigOperators
open Real Erdos101Tensor

noncomputable def entropy {E : Type*} [Fintype E] (p : E → ℝ) : ℝ :=
  -(∑ e, p e * log (p e))

def push {E A : Type*} [Fintype E] [DecidableEq A] (val : E → A) (p : E → ℝ) (a : A) : ℝ :=
  ∑ e, if val e=a then p e else 0

theorem push_nonneg {E A : Type*} [Fintype E] [DecidableEq A]
    (val : E → A) (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) (a : A) : 0 ≤ push val p a :=
  Finset.sum_nonneg fun e _ => by split <;> simp [hp]

theorem push_weight {E A : Type*} [Fintype E] [Fintype A] [DecidableEq A]
    (val : E → A) (p : E → ℝ) (f : A → ℝ) :
    (∑ a, push val p a * f a) = ∑ e, p e * f (val e) := by
  classical
  unfold push
  simp_rw [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [eq_comm]

theorem push_total {E A : Type*} [Fintype E] [Fintype A] [DecidableEq A]
    (val : E → A) (p : E → ℝ) : (∑ a, push val p a) = ∑ e, p e := by
  simpa only [mul_one] using push_weight val p (fun _ => 1)

/-- Gibbs's inequality in the unnormalized partition-function form. -/
private theorem log_partition {A : Type*} [Fintype A]
    (p g : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hg : ∀ a, 0 ≤ g a)
    (total : ∑ a, p a=1) (support : ∀ a, 0 < p a → 0 < g a)
    (mass : 0 < ∑ a, g a) :
    (∑ a, p a * log (g a)) ≤ log (∑ a, g a) - entropy p := by
  let Z := ∑ a, g a
  have point (a : A) :
      p a*(log (g a)-log Z-log (p a)) ≤ g a/Z-p a := by
    obtain h | h := (hp a).eq_or_lt
    · rw [← h,zero_mul,sub_zero]
      exact div_nonneg (hg a) mass.le
    have v := log_le_sub_one_of_pos (div_pos (div_pos (support a h) mass) h)
    have m := mul_le_mul_of_nonneg_left v h.le
    rw [log_div (div_ne_zero (support a h).ne' mass.ne') h.ne',
      log_div (support a h).ne' mass.ne'] at m
    have cancel : p a*(g a/Z/p a-1) = g a/Z-p a := by field_simp [h.ne', mass.ne']
    rwa [cancel] at m
  have summed := Finset.sum_le_sum (fun a (_ : a∈Finset.univ) => point a)
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_div,total,one_mul] at summed
  change (∑ a, p a * log (g a)) - log Z - (∑ a, p a * log (p a)) ≤ Z/Z - 1 at summed
  rw [div_self mass.ne'] at summed
  unfold entropy
  linarith

/-- The entropy inequality for arbitrary laws implies the finite L^r bound. -/
theorem of_entropy {I A E : Type*} [Fintype I] [Fintype A] [Fintype E] [DecidableEq A]
    (symbol : E → I → A) {r : ℝ} (hr : 0 < r)
    (h : ∀ p : E → ℝ, (∀ e, 0 ≤ p e) → (∑ e, p e)=1 →
      r * entropy p ≤ ∑ i, entropy (push (fun e => symbol e i) p))
    (f : I → A → ℝ) (hf : ∀ i a, 0 ≤ f i a) :
    form symbol f ≤ ∏ i, ell r (f i) := by
  classical
  let v (e : E) := ∏ i, f i (symbol e i)
  let W := ∑ e, v e
  have vn (e : E) : 0 ≤ v e := Finset.prod_nonneg fun i _ => hf _ _
  have Wn : 0 ≤ W := Finset.sum_nonneg fun e _ => vn e
  change W ≤ ∏ i, ell r (f i)
  obtain Wzero | Wpos := Wn.eq_or_lt
  · rw [← Wzero]
    apply Finset.prod_nonneg
    intro i _
    unfold ell
    exact rpow_nonneg (Finset.sum_nonneg fun a _ => rpow_nonneg (hf i a) _) _
  let p (e : E) := v e/W
  let q (i : I) := push (fun e => symbol e i) p
  let powers (i : I) (a : A) := (f i a)^r
  let Z (i : I) := ∑ a, powers i a
  have pn (e : E) : 0 ≤ p e := div_nonneg (vn e) Wpos.le
  have ptotal : ∑ e, p e=1 := by unfold p; rw [← Finset.sum_div]; exact div_self Wpos.ne'
  have qn (i : I) : ∀ a, 0 ≤ q i a := push_nonneg _ _ pn
  have qtotal (i : I) : ∑ a, q i a=1 := (push_total _ _).trans ptotal
  have gn (i : I) (a : A) : 0 ≤ powers i a := rpow_nonneg (hf i a) _
  have factor (e : E) (i : I) (he : 0 < v e) : 0 < f i (symbol e i) := by
    refine (hf i _).lt_of_ne fun hz => he.ne' ?_
    exact Finset.prod_eq_zero (Finset.mem_univ i) hz.symm
  have ex : ∃ e, 0 < v e := by
    by_contra! hnone
    have hz : W=0 := Finset.sum_eq_zero fun e _ => le_antisymm (hnone e) (vn e)
    exact Wpos.ne' hz
  have posZ (i : I) : 0 < Z i := by
    obtain ⟨e,he⟩ := ex
    have lp : 0 < powers i (symbol e i) := rpow_pos_of_pos (factor e i he) _
    exact lp.trans_le (Finset.single_le_sum (fun a _ => gn i a) (Finset.mem_univ _))
  have support (i : I) (a : A) (pos : 0 < q i a) : 0 < f i a := by
    refine (hf i a).lt_of_ne fun hz => pos.ne' ?_
    unfold q push
    apply Finset.sum_eq_zero
    intro e _
    split
    · rename_i eq
      change symbol e i = a at eq
      have zi : f i (symbol e i) = 0 := by rw [eq]; exact hz.symm
      change v e/W=0
      rw [show v e=0 from Finset.prod_eq_zero (Finset.mem_univ i) zi,zero_div]
    · rfl
  have score :
      (∑ e, p e*log (v e)) = ∑ i, ∑ a, q i a*log (f i a) := by
    calc
      _ = ∑ e, ∑ i, p e*log (f i (symbol e i)) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        obtain hz | he := (vn e).eq_or_lt
        · simp [p,← hz]
        rw [← Finset.mul_sum]
        congr 1
        exact Real.log_prod (fun i _ => (factor e i he).ne')
      _ = ∑ i, ∑ e, p e*log (f i (symbol e i)) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ =>
        (push_weight (fun e : E => symbol e i) p (fun a : A => log (f i a))).symm
  have totalLog : log W = entropy p + ∑ e, p e*log (v e) := by
    have eq (e : E) : p e*log (v e) = p e*log (p e)+p e*log W := by
      obtain hz | he := (vn e).eq_or_lt
      · simp [p,← hz]
      have pe : 0 < p e := div_pos he Wpos
      have same : p e*W = v e := div_mul_cancel₀ _ Wpos.ne'
      have logSame := Real.log_mul pe.ne' Wpos.ne'
      rw [same] at logSame
      rw [logSame,mul_add]
    unfold entropy
    simp_rw [eq,Finset.sum_add_distrib,← Finset.sum_mul,ptotal,one_mul]
    ring
  have projected (i : I) :
      r*(∑ a, q i a*log (f i a)) ≤ log (Z i)-entropy (q i) := by
    have lp := log_partition (q i) (powers i) (qn i) (gn i) (qtotal i)
      (fun a pa => rpow_pos_of_pos (support i a pa) _) (posZ i)
    have eq (a : A) : q i a*log (powers i a) = r*(q i a*log (f i a)) := by
      obtain hz | pos := (qn i a).eq_or_lt
      · simp [← hz]
      unfold powers
      rw [Real.log_rpow (support i a pos)]
      ring
    simp_rw [eq,← Finset.mul_sum] at lp
    exact lp
  have projSum := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => projected i)
  rw [← Finset.mul_sum,Finset.sum_sub_distrib] at projSum
  have whole : r*log W ≤ ∑ i, log (Z i) := by
    rw [totalLog,score,mul_add]
    have ent := h p pn ptotal
    linarith
  have normPos (i : I) : 0 < ell r (f i) := rpow_pos_of_pos (posZ i) _
  have normLog :
      log (∏ i, ell r (f i)) = (∑ i, log (Z i))/r := by
    rw [Real.log_prod (fun i _ => (normPos i).ne')]
    have eq (i : I) : log (ell r (f i)) = log (Z i)/r := by
      change log (Z i ^ r⁻¹) = _
      rw [Real.log_rpow (posZ i),div_eq_mul_inv,mul_comm]
    simp_rw [eq,← Finset.sum_div]
  apply (Real.log_le_log_iff Wpos (Finset.prod_pos fun i _ => normPos i)).mp
  rw [normLog,le_div_iff₀ hr,mul_comm]
  exact whole

end Erdos101Entropy

#print axioms Erdos101Entropy.push_weight
#print axioms Erdos101Entropy.of_entropy
