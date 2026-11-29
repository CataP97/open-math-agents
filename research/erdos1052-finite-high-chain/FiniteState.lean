import RationalLimit

/-! A finite quantitative version of the bounded integer-state obstruction. -/

namespace Erdos1052FiniteHighChain

open Erdos1052Unary Function
open private step_exp_le from RationalLimit

set_option maxHeartbeats 1000000 in
theorem bounded_state_length {value exponent : ℕ → ℕ} {state : ℕ → ℤ} {L B : ℕ}
    (hB : 0 < B) (hprime : ∀ j ≤ L, (value j).Prime ∧ value j ≠ 2)
    (hpositive : ∀ j < L, 0 < exponent j)
    (advance : ∀ j < L, value (j+1)+1 = 2^exponent j * value j)
    (inBounds : ∀ j ≤ L, 0 < state j ∧ state j ≤ (B:ℤ))
    (step : ∀ j < L, state (j+1)+B = (2:ℤ)^exponent j * state j) :
    L < B+B*(2*B)^B*value 0 := by
  by_contra! hlong
  have hBL : B ≤ L := by omega
  have range_step (i : ℕ) (hi : i < L) :
      (B:ℤ) < (2:ℤ)^exponent i * state i ∧ (2:ℤ)^exponent i * state i ≤ 2*(B:ℤ) := by
    rw [←step i hi]
    obtain ⟨hl,hu⟩ := inBounds (i+1) (by omega)
    omega
  have det {i j : ℕ} (hi : i < L) (hj : j < L) (he : state i = state j) :
      exponent i = exponent j ∧ state (i+1) = state (j+1) := by
    obtain ⟨il,ir⟩ := range_step i hi
    obtain ⟨jl,jr⟩ := range_step j hj
    rw [←he] at jl jr
    have he' : exponent i = exponent j := le_antisymm
      (step_exp_le (inBounds i hi.le).1 jl ir)
      (step_exp_le (inBounds i hi.le).1 il jr)
    have hstep := step i hi
    rw [he',he,←step j hj] at hstep
    exact ⟨he',add_right_cancel hstep⟩
  let encode (i : Fin (B+1)) : Fin B :=
    ⟨(state i).toNat-1, by
      have hi : i.val ≤ L := (Nat.lt_succ_iff.mp i.isLt).trans hBL
      obtain ⟨hp,hu⟩ := inBounds i hi
      omega⟩
  obtain ⟨i,j,hij,hjB,hEq⟩ : ∃ i j : ℕ, i < j ∧ j ≤ B ∧ state i = state j := by
    obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt encode (by simp)
    have hi : i.val ≤ B := Nat.lt_succ_iff.mp i.isLt
    have hj : j.val ≤ B := Nat.lt_succ_iff.mp j.isLt
    have hvalue : state i = state j := by
      have h := congrArg Fin.val he
      change (state i).toNat-1 = (state j).toNat-1 at h
      have h1 := (inBounds i (hi.trans hBL)).1
      have h2 := (inBounds j (hj.trans hBL)).1
      omega
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hne (Fin.ext h)) with hlt | hgt
    · exact ⟨i,j,hlt,hj,hvalue⟩
    · exact ⟨j,i,hgt,hi,hvalue.symm⟩
  let K := j-i
  have hK : 0 < K := by omega
  have hKB : K ≤ B := by omega
  have rstate (t : ℕ) (ht : j+t ≤ L) : state (i+t) = state (j+t) := by
    induction t with
    | zero => simpa using hEq
    | succ t ih =>
      have h := (det (i:=i+t) (j:=j+t) (by omega) (by omega) (ih (by omega))).2
      simpa only [Nat.add_assoc] using h
  let periodic (t : ℕ) := exponent (i+t%K)
  have hper : Periodic periodic K := by
    intro t
    dsimp only [periodic]
    rw [Nat.add_mod_right]
  have hAgree (t : ℕ) (ht : i+t < L) : exponent (i+t) = periodic t := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases htK : t < K
      · simp only [periodic,Nat.mod_eq_of_lt htK]
      have htk : t-K < t := by omega
      have hjt : j+(t-K) = i+t := by omega
      have hrec := (det (i:=i+(t-K)) (j:=j+(t-K)) (by omega) (by omega)
        (rstate (t-K) (by omega))).1
      have hrem : (t-K)%K = t%K := by
        conv_rhs => rw [← Nat.sub_add_cancel (show K ≤ t by omega)]
        exact (Nat.add_mod_right _ _).symm
      calc
        _ = exponent (i+(t-K)) := by rw [←hjt,←hrec]
        _ = periodic (t-K) := ih _ htk (by omega)
        _ = _ := by simp only [periodic,hrem]
  have hpow (t) (ht : t < L) : 2^exponent t ≤ 2*B := by
    have hs : 1 ≤ state t := by have := (inBounds t ht.le).1; omega
    have hbound := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (2:ℤ)^exponent t)
    have h := (mul_one ((2:ℤ)^exponent t)).symm.trans_le
      (hbound.trans (range_step t ht).2)
    exact_mod_cast h
  have hvBound (t) (ht : t ≤ B) : value t ≤ (2*B)^t * value 0 := by
    induction t with
    | zero => simp
    | succ t ih =>
      have htL : t < L := by omega
      have hv := advance t htL
      have hnext : value (t+1) ≤ (2*B)*value t := by
        have hm := Nat.mul_le_mul_right (value t) (hpow t htL)
        omega
      calc
        _ ≤ _ := hnext
        _ ≤ (2*B)*((2*B)^t*value 0) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = _ := by rw [pow_succ]; ring
  have hiV : value i ≤ (2*B)^B*value 0 := (hvBound i (by omega)).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hroom : i+value i*K ≤ L := by
    have hmul := Nat.mul_le_mul hiV hKB
    have hrewrite : ((2*B)^B*value 0)*B = B*(2*B)^B*value 0 := by ring
    rw [hrewrite] at hmul
    omega
  have hpi := hprime i (by omega)
  obtain ⟨m,hm,hmb,hdvd⟩ := periodic_block_return (fun t => value (i+t)) periodic
    (by simpa using hpi.1) (by simpa using hpi.2) hper (by
      intro t ht
      change t < value i*K at ht
      have ht' : i+t < L := by omega
      simpa only [Nat.add_assoc,hAgree t ht'] using advance (i+t) ht')
  have hEnd : i+m*K ≤ L := (Nat.add_le_add_left (Nat.mul_le_mul_right K hmb) i).trans hroom
  have strict (j : ℕ) (hj : j < L) : value j < value (j+1) := by
    have hp := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (hpositive j hj)
    rw [pow_one] at hp
    have hm := Nat.mul_le_mul_right (value j) hp
    have hv := advance j hj
    have h2 := (hprime j hj.le).1.two_le
    omega
  have strict_prefix (t : ℕ) (ht : 0 < t) (htL : i+t ≤ L) : value i < value (i+t) := by
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht0 : t=0
      · subst t
        simpa only [Nat.zero_add] using strict i (by omega)
      · exact (ih (by omega) (by omega)).trans (strict (i+t) (by omega))
  have hlt := strict_prefix (m*K) (Nat.mul_pos hm hK) hEnd
  exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hpi.1 (hprime _ hEnd).1).mp hdvd)

#print axioms bounded_state_length

end Erdos1052FiniteHighChain
