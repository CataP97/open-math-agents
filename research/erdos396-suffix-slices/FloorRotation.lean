import StrideThreshold

/-! Rotate a floor-sum by counting the same lattice points in the other order. -/

namespace Erdos396Strided

open Finset

theorem floor_normalize {q a b count : ℕ} (positive : 0 < q) :
    floorProgression q b a count =
      (a/q)*(∑ i∈range count, i)+(b/q)*count+
        floorProgression q (b%q) (a%q) count := by
  have point (i : ℕ) : (b+a*i)/q = (a/q)*i+(b/q)+(b%q+(a%q)*i)/q := by
    have decompose : b+a*i=(b%q+(a%q)*i)+q*((a/q)*i+b/q) := by
      have ha := Nat.div_add_mod a q
      have hb := Nat.div_add_mod b q
      calc
        b+a*i = (q*(b/q)+b%q)+a*i := congrArg (fun x : ℕ => x+a*i) hb.symm
        _ = (q*(b/q)+b%q)+(q*(a/q)+a%q)*i :=
          congrArg (fun y : ℕ => (q*(b/q)+b%q)+y*i) ha.symm
        _ = _ := by ring
    rw [decompose,Nat.add_mul_div_left _ _ positive]
    omega
  unfold floorProgression
  simp only [point,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul, Nat.cast_id]
  rw [Nat.mul_comm count (b/q)]

private theorem row_filter_card {q a b n i : ℕ} (positive : 0 < q) (ih : i < n) :
    ((Icc 1 ((a*n+b)/q)).filter (fun j => q*j ≤ a*i+b)).card = (a*i+b)/q := by
  have upper : (a*i+b)/q ≤ (a*n+b)/q := Nat.div_le_div_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ ih.le) _)
  have setEq : ((Icc 1 ((a*n+b)/q)).filter (fun j => q*j ≤ a*i+b)) =
      Icc 1 ((a*i+b)/q) := by
    ext j
    simp only [mem_filter,mem_Icc]
    have bound : j ≤ (a*i+b)/q ↔ q*j ≤ a*i+b := by
      rw [Nat.le_div_iff_mul_le positive,Nat.mul_comm j]
    omega
  rw [setEq,Nat.card_Icc]
  simp

private theorem column_filter_card {q a b n j : ℕ} (a0 : 0 < a) (q0 : 0 < q)
    (bSmall : b < q) (hj : j∈Icc 1 ((a*n+b)/q)) :
    ((range n).filter (fun i => q*j ≤ a*i+b)).card = (a*n+b-q*j)/a := by
  let k := (a*n+b-q*j)/a
  obtain ⟨j1,jmax⟩ := mem_Icc.mp hj
  have upper : q*j ≤ a*n+b := by
    have h := (Nat.le_div_iff_mul_le q0).mp jmax
    rwa [Nat.mul_comm j] at h
  have lower : b ≤ q*j := bSmall.le.trans (by
    have h := Nat.mul_le_mul_left q j1
    simpa only [Nat.mul_one] using h)
  have kN : k ≤ n := calc
    k ≤ (a*n)/a := Nat.div_le_div_right (show a*n+b-q*j ≤ a*n by omega)
    _ = n := by rw [Nat.mul_comm a n,Nat.mul_div_cancel _ a0]
  have aligned (i : ℕ) (hi : i < n) : q*j ≤ a*i+b ↔ n-k ≤ i := by
    have decompose : a*(n-i)+a*i=a*n := by
      rw [←Nat.mul_add,Nat.sub_add_cancel hi.le]
    have kBound : n-i ≤ k ↔ a*(n-i) ≤ a*n+b-q*j := by
      unfold k
      rw [Nat.le_div_iff_mul_le a0,Nat.mul_comm (n-i)]
    omega
  have setEq : ((range n).filter (fun i => q*j ≤ a*i+b))=Ico (n-k) n := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    by_cases h : i < n
    · simp [h,aligned i h]
    · simp [h]
  rw [setEq,Nat.card_Ico]
  change n-(n-k)=k
  exact Nat.sub_sub_self kN

theorem floor_rotate {q a b n : ℕ} (a0 : 0 < a) (q0 : 0 < q) (bSmall : b < q) :
    floorProgression q b a n =
      floorProgression a ((a*n+b)%q) q ((a*n+b)/q) := by
  let layers := Icc 1 ((a*n+b)/q)
  let hit (i j : ℕ) : ℕ := if q*j ≤ a*i+b then 1 else 0
  have row (i : ℕ) (hi : i∈range n) :
      (b+a*i)/q = ∑ j∈layers, hit i j := by
    unfold hit
    rw [←Finset.sum_filter,←Finset.card_eq_sum_ones,Nat.add_comm b]
    exact (row_filter_card q0 (mem_range.mp hi)).symm
  have col (j : ℕ) (hj : j∈layers) :
      (∑ i∈range n, hit i j)=(a*n+b-q*j)/a := by
    unfold hit
    rw [←Finset.sum_filter,←Finset.card_eq_sum_ones]
    exact column_filter_card a0 q0 bSmall hj
  unfold floorProgression
  calc
    _ = ∑ i∈range n, ∑ j∈layers, hit i j := sum_congr rfl row
    _ = ∑ j∈layers, ∑ i∈range n, hit i j := sum_comm
    _ = ∑ j∈layers, (a*n+b-q*j)/a := sum_congr rfl col
    _ = ∑ i∈range ((a*n+b)/q), ((a*n+b)%q+q*i)/a := by
      let Q := (a*n+b)/q
      apply Finset.sum_bij (fun j _ => Q-j)
      · intro j hj
        obtain ⟨left,right⟩ := mem_Icc.mp hj
        exact mem_range.mpr (by omega)
      · intro u hu v hv equal
        have u0 := (mem_Icc.mp hu).2
        have v0 := (mem_Icc.mp hv).2
        omega
      · intro i hi
        have lt := mem_range.mp hi
        refine ⟨Q-i,mem_Icc.mpr ⟨by omega,Nat.sub_le _ _⟩,?_⟩
        omega
      · intro j hj
        have jQ := (mem_Icc.mp hj).2
        have expansion : q*Q+(a*n+b)%q=a*n+b := Nat.div_add_mod _ _
        have split : q*(Q-j)+q*j=q*Q := by rw [←Nat.mul_add,Nat.sub_add_cancel jQ]
        have e : a*n+b-q*j=(a*n+b)%q+q*(Q-j) := by omega
        rw [e]

end Erdos396Strided

#print axioms Erdos396Strided.floor_normalize
#print axioms Erdos396Strided.floor_rotate
