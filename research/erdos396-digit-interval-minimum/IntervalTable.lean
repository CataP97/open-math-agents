import ResidueDigits
import UniformWindow

/-! A table of 16 base-p states certifies a uniform interval deficit. -/

namespace Erdos396DigitInterval

open Finset Erdos396PrefixInterval

def State.index (s : State) : Fin 16 :=
  ⟨s.widthBorrow.toNat+2*s.doublingCarry.toNat+
    4*s.lowerBorrow.toNat+8*s.upperBorrow.toNat, by
    rcases s with ⟨a,b,c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide⟩

def State.fromIndex (i : Fin 16) : State :=
  ⟨i.val%2 == 1,i.val/2%2 == 1,i.val/4%2 == 1,i.val/8%2 == 1⟩

@[simp] theorem State.fromIndex_index (s : State) : State.fromIndex s.index = s := by
  rcases s with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def terminal (s : State) : Option ℤ :=
  if s.lowerBorrow || s.upperBorrow then none else some 0

def takeMin (left right : Option ℤ) : Option ℤ :=
  match left, right with
  | none, r => r
  | l, none => l
  | some a, some b => some (min a b)

private def AtMost (goal : ℤ) (o : Option ℤ) : Prop :=
  ∃ x, o=some x ∧ x ≤ goal

private theorem left_le_min {v : ℤ} {a b : Option ℤ} (h : AtMost v a) :
    AtMost v (takeMin a b) := by
  obtain ⟨x,rfl,hx⟩ := h
  cases b with
  | none => exact ⟨x,rfl,hx⟩
  | some y => exact ⟨min x y,rfl,(min_le_left _ _).trans hx⟩

private theorem right_le_min {v : ℤ} {a b : Option ℤ} (h : AtMost v b) :
    AtMost v (takeMin a b) := by
  obtain ⟨x,rfl,hx⟩ := h
  cases a with
  | none => exact ⟨x,rfl,hx⟩
  | some y => exact ⟨min y x,rfl,(min_le_right _ _).trans hx⟩

private theorem fold_min_keeps {α : Type} {v : ℤ} (f : α → Option ℤ)
    (digits : List α) {seed : Option ℤ} (h : AtMost v seed) :
    AtMost v (digits.foldl (fun soFar a => takeMin soFar (f a)) seed) := by
  induction digits generalizing seed with
  | nil => exact h
  | cons a l ih => exact ih (left_le_min (b:=f a) h)

private theorem fold_min_member {α : Type} {v : ℤ} (f : α → Option ℤ)
    (digits : List α) {a : α} (ha : a∈digits) {seed : Option ℤ} (h : AtMost v (f a)) :
    AtMost v (digits.foldl (fun soFar b => takeMin soFar (f b)) seed) := by
  induction digits generalizing seed with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl | rest
    · exact fold_min_keeps f l (right_le_min h)
    · exact ih rest

def extend (p w lo hi j : ℕ) (after : Vector (Option ℤ) 16) (s : State) :
    Option ℤ :=
  (List.range p).foldl (fun soFar d =>
    let t := step p w lo hi j d s
    takeMin soFar ((after.get t.index).map (fun r => reward p w (j+1) t+r))) none

def table (p w lo hi : ℕ) (j : ℕ) : ℕ → Vector (Option ℤ) 16
  | 0 => Vector.ofFn (fun i => terminal (State.fromIndex i))
  | k+1 =>
    let after := table p w lo hi (j+1) k
    Vector.ofFn (fun i => extend p w lo hi j after (State.fromIndex i))

def actualTail (p w n : ℕ) (j : ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => scaleDeficit (p^(j+1)) w n + actualTail p w n (j+1) k

theorem actualTail_sum (p w n j k : ℕ) :
    actualTail p w n j k =
      ∑ i∈Ico (j+1) (j+k+1), scaleDeficit (p^i) w n := by
  induction k generalizing j with
  | zero => simp [actualTail]
  | succ k ih =>
    rw [actualTail,ih]
    have hIdx : j+1 < j+(k+1)+1 := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot hIdx]
    have eq : j+(k+1)+1 = j+1+k+1 := by omega
    rw [eq]

private theorem vector_get_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  exact Vector.getElem_ofFn i.isLt

private theorem table_lower {p w lo hi n : ℕ}
    (positive : 0 < p) (fit : w ≤ n) (left : lo ≤ n) (right : n ≤ hi)
    (j k : ℕ) (room : hi < p^(j+k)) :
    AtMost (actualTail p w n j k)
      ((table p w lo hi j k).get (actualState p w lo hi j n).index) := by
  induction k generalizing j with
  | zero =>
    have hhi : hi < p^j := by simpa only [Nat.add_zero] using room
    have hlow : lo < p^j := (left.trans right).trans_lt hhi
    have hmid : n < p^j := right.trans_lt hhi
    have hnotL : ¬ n < lo := not_lt_of_ge left
    have hnotR : ¬ hi < n := not_lt_of_ge right
    rw [table,vector_get_ofFn,State.fromIndex_index,actualTail]
    refine ⟨0,?_,le_rfl⟩
    simp [terminal,actualState,Nat.mod_eq_of_lt hhi,Nat.mod_eq_of_lt hlow,Nat.mod_eq_of_lt hmid,
      hnotL,hnotR]
  | succ k ih =>
    have room_next : hi < p^(j+1+k) := by
      have eq : j+1+k=j+(k+1) := by omega
      simpa only [eq] using room
    obtain ⟨v,hv,hLe⟩ := ih (j+1) room_next
    rw [table,vector_get_ofFn,State.fromIndex_index,actualTail]
    unfold extend
    have hd : radixDigit p j n ∈ List.range p := List.mem_range.mpr (Nat.mod_lt _ positive)
    apply fold_min_member _ _ hd
    simp only [actual_step positive]
    rw [hv, Option.map_some, reward_actual positive fit]
    exact ⟨_,rfl,Int.add_le_add_left hLe _⟩

def intervalMinimum (p w lo hi digits : ℕ) : Option ℤ :=
  (table p w lo hi 0 digits).get start.index

theorem interval_minimum_lower {p w lo hi n digits : ℕ} (positive : 0 < p)
    (fit : w ≤ n) (left : lo ≤ n) (right : n ≤ hi) (room : hi < p^digits) :
    ∃ z, intervalMinimum p w lo hi digits=some z ∧
      z ≤ sumDeficit p w n (digits+1) := by
  have b := table_lower positive fit left right 0 digits (by simpa only [Nat.zero_add] using room)
  rw [actualTail_sum, Nat.zero_add, Nat.zero_add, actual_start] at b
  exact b

theorem digit_interval_obstruction {p w lo hi digits : ℕ} {value : ℤ}
    (prime : p.Prime) (fit : w ≤ lo) (room : 2*hi < p^digits)
    (result : intervalMinimum p w lo hi digits=some value) (strict : 0 < value) :
    ∀ n, lo ≤ n → n ≤ hi → ¬ n.descFactorial w ∣ n.centralBinom := by
  intro n left right
  have hiRoom : hi < p^digits := by omega
  obtain ⟨z,hz,hzLe⟩ := interval_minimum_lower prime.pos (fit.trans left) left right hiRoom
  rw [result,Option.some.injEq] at hz
  subst z
  have step : p^digits ≤ p^(digits+1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right _ prime.pos
  exact positive_deficit_excluded prime (fit.trans left) (by omega)
    (lt_of_le_of_lt (by omega : 2*n ≤ 2*hi) (room.trans_le step)) (strict.trans_le hzLe)

end Erdos396DigitInterval

#print axioms Erdos396DigitInterval.State.fromIndex_index
#print axioms Erdos396DigitInterval.actualTail_sum
#print axioms Erdos396DigitInterval.interval_minimum_lower
#print axioms Erdos396DigitInterval.digit_interval_obstruction
