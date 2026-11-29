import PrefixEnvelope

/-! Convert the exact prefix tests to independent conditions on digits. -/

namespace Erdos396PrimeEnvelope

def digit (p n j : ℕ) : ℕ := (n/p^j)%p

def carryFloor (p j : ℕ) : ℕ := if j=0 then p/2+1 else p/2

theorem digit_lt {p : ℕ} (hp : 0 < p) (n j : ℕ) : digit p n j < p :=
  Nat.mod_lt _ hp

theorem residue_succ {p : ℕ} (hp : 0 < p) (n j : ℕ) :
    n%p^(j+1) = n%p^j+p^j*digit p n j := by
  let a := p^j
  have ap : 0 < a := pow_pos hp _
  have repr : n = (a*p)*(n/a/p)+(n%a+a*digit p n j) := by
    calc
      n = n%a+a*(n/a) := (Nat.mod_add_div n a).symm
      _ = n%a+a*(digit p n j+p*(n/a/p)) := by
        rw [show digit p n j+p*(n/a/p)=n/a from Nat.mod_add_div (n/a) p]
      _ = _ := by ring
  have digitCap := Nat.mul_le_mul_left a (Nat.succ_le_of_lt (digit_lt hp n j))
  rw [Nat.mul_succ] at digitCap
  have small : n%a+a*digit p n j < a*p := by
    have := Nat.mod_lt n ap
    omega
  change n%p^(j+1) = n%a+a*digit p n j
  have pa : p^(j+1)=a*p := pow_succ p j
  rw [pa]
  conv_lhs => rw [repr,Nat.mul_add_mod,Nat.mod_eq_of_lt small]

theorem prefix_iff_digits {p m k n : ℕ} (hp : 0 < p) :
    PrefixDominates p m k n ↔ ∀ j < m, digit p k j ≤ digit p n j := by
  constructor
  · intro h j jm
    have pos : 0 < p^j := pow_pos hp _
    have diff := h (j+1) (Nat.succ_pos _) (by omega)
    simp_rw [residue_succ hp] at diff
    by_contra! bad
    have mul := Nat.mul_le_mul_left (p^j)
      (show digit p n j+1 ≤ digit p k j by omega)
    rw [Nat.mul_succ] at mul
    have low := Nat.mod_lt n pos
    have below : n%p^j+p^j*digit p n j < p^j*digit p k j := by
      calc
        _ < p^j*digit p n j+p^j := by omega
        _ ≤ _ := mul
    exact (not_lt_of_ge diff) (below.trans_le (Nat.le_add_left _ _))
  · intro h
    have res (i : ℕ) : i ≤ m → k%p^i ≤ n%p^i := by
      induction i with
      | zero =>
        intro _
        simp only [pow_zero, Nat.mod_one, le_refl]
      | succ j ih =>
        intro top
        simp_rw [residue_succ hp]
        exact Nat.add_le_add (ih (by omega)) (Nat.mul_le_mul_left _ (h j (by omega)))
    exact fun i _ hi => res i hi

theorem carries_iff_digits {p m n : ℕ} (prime : p.Prime) (odd : p ≠ 2) :
    FullCarries p m n ↔ ∀ j < m, carryFloor p j ≤ digit p n j := by
  have pp := prime.pos
  have shape : 2*(p/2)+1=p := by
    have h := Nat.odd_iff.mp (prime.odd_of_ne_two odd)
    omega
  constructor
  · intro full j jm
    by_cases zero : j=0
    · subst j
      have c := full 1 (by decide) (by omega)
      simp only [pow_one] at c
      simp [carryFloor,digit]
      omega
    · have c := full (j+1) (by omega) (by omega)
      simp_rw [residue_succ pp] at c
      rw [pow_succ] at c
      unfold carryFloor
      rw [if_neg zero]
      by_contra! small
      have rel : 2*digit p n j+2 ≤ p := by omega
      have mul := Nat.mul_le_mul_left (p^j) rel
      have rem := Nat.mod_lt n (pow_pos pp j)
      nlinarith only [c,mul,rem]
  · intro floors i
    induction i with
    | zero => omega
    | succ j ih =>
      intro _ top
      have b := floors j (by omega)
      by_cases zero : j=0
      · subst j
        simp [carryFloor,digit] at b
        simp only [zero_add, pow_one]
        omega
      · simp only [carryFloor,if_neg zero] at b
        have past := ih (by omega) (by omega)
        have rel : p ≤ 2*digit p n j+1 := by omega
        have mul := Nat.mul_le_mul_left (p^j) rel
        simp_rw [residue_succ pp]
        rw [pow_succ]
        nlinarith only [past,mul]

end Erdos396PrimeEnvelope

#print axioms Erdos396PrimeEnvelope.residue_succ
#print axioms Erdos396PrimeEnvelope.prefix_iff_digits
#print axioms Erdos396PrimeEnvelope.carries_iff_digits
