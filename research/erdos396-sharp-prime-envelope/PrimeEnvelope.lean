import PowerShift

/-! Sharp single-prime supply and window demand at prime-power endpoints. -/

namespace Erdos396PrimeEnvelope

open Finset Erdos396Witness Erdos396PowerShift

private theorem count_upper (p n levels : ℕ) : carryCount p n levels ≤ levels-1 := by
  unfold carryCount
  exact Finset.card_filter_le _ _ |>.trans_eq (Nat.card_Ico _ _)

private theorem central_upper_of_cut {p n m : ℕ} (pr : p.Prime) (h : n+n < p^m) :
    n.centralBinom.factorization p ≤ m-1 := by
  rw [central_valuation pr h]
  exact count_upper p n m

theorem double_lt_next_prime_power {p n m : ℕ} (pr : p.Prime) (h : n < p^m) :
    n+n < p^(m+1) := by
  rw [pow_succ]
  have two := Nat.mul_le_mul_left (p^m) pr.two_le
  omega

theorem central_below_prime_power {p n m : ℕ} (pr : p.Prime) (h : n < p^m) :
    n.centralBinom.factorization p ≤ m := by
  have cap := central_upper_of_cut pr (double_lt_next_prime_power pr h)
  omega

private theorem last_remainder {p m i : ℕ} (pr : p.Prime) (ipos : 0 < i) (bound : i ≤ m) :
    (p^m-1) % p^i = p^i-1 := by
  let n := p^m-1
  let a := p^i
  have pl : 0 < p^m := pow_pos pr.pos _
  have al : 1 < a := one_lt_pow' pr.one_lt ipos.ne'
  have n1 : n+1=p^m := by unfold n; omega
  have z : (n+1)%a=0 := by
    rw [n1]
    exact Nat.mod_eq_zero_of_dvd (pow_dvd_pow p bound)
  have md := Nat.add_mod n 1 a
  rw [z,Nat.mod_eq_of_lt al] at md
  have r := Nat.mod_lt n (by omega : 0 < a)
  by_contra! e
  have rSmall : n%a+1<a := by change n%a≠a-1 at e; omega
  rw [Nat.mod_eq_of_lt rSmall] at md
  omega

theorem central_at_last_digits {p m : ℕ} (pr : p.Prime) :
    (p^m-1).centralBinom.factorization p=m := by
  let n := p^m-1
  have bound : n<p^m := by unfold n; have := pow_pos pr.pos m; omega
  change n.centralBinom.factorization p=m
  rw [central_valuation pr (double_lt_next_prime_power pr bound)]
  unfold carryCount
  have all : (Ico 1 (m+1)).filter (fun i => p^i ≤ n%p^i+n%p^i) = Ico 1 (m+1) := by
    apply Finset.filter_eq_self.mpr
    intro i hi
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hi
    have ip := Nat.one_le_iff_ne_zero.mp lo
    change p^i ≤ (p^m-1)%p^i+(p^m-1)%p^i
    rw [last_remainder pr (Nat.pos_of_ne_zero ip) (by omega)]
    have large := one_lt_pow' pr.one_lt ip
    omega
  rw [all,Nat.card_Ico]
  omega

/-- For odd primes the first endpoint attaining m carries is the ceiling
of half a prime power. -/
theorem odd_attains_half_power {p m : ℕ} (pr : p.Prime) (odd : p ≠ 2) :
    ((p^m+1)/2).centralBinom.factorization p=m := by
  let n := (p^m+1)/2
  have p3 : 3 ≤ p := by have := pr.two_le; omega
  have md := Nat.odd_iff.mp ((pr.odd_of_ne_two odd).pow (n := m))
  have two : n+n=p^m+1 := by unfold n; omega
  have big : n+n < p^(m+1) := by
    rw [two,pow_succ]
    have r := Nat.mul_le_mul_left (p^m) p3
    have := pow_pos pr.pos m
    omega
  change n.centralBinom.factorization p=m
  rw [central_valuation pr big]
  unfold carryCount
  have all : (Ico 1 (m+1)).filter (fun i => p^i ≤ n%p^i+n%p^i) = Ico 1 (m+1) := by
    apply Finset.filter_eq_self.mpr
    intro i h
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp h
    let a := p^i
    have lp : 1 < a := one_lt_pow' pr.one_lt (by omega)
    obtain ⟨j,e⟩ := pow_dvd_pow p (show i ≤ m by omega)
    have target : (n+n)%a=1 := by
      rw [two]
      change (p^m+1)%p^i=1
      rw [e,Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt lp
    have mod := Nat.add_mod n n a
    rw [target] at mod
    change a ≤ n%a+n%a
    by_contra! small
    rw [Nat.mod_eq_of_lt small] at mod
    omega
  rw [all,Nat.card_Ico]
  omega

theorem odd_least_endpoint {p n m : ℕ} (pr : p.Prime) (positive : 0 < n)
    (many : m ≤ n.centralBinom.factorization p) : (p^m+1)/2 ≤ n := by
  by_contra! small
  have mpos : 0 < m := by
    by_contra! zero
    have e : m=0 := by omega
    simp [e] at small
    omega
  have short : n+n<p^m := by omega
  have cap := central_upper_of_cut pr short
  omega

private theorem choose_at_last_digits {p m k : ℕ} (pr : p.Prime) (hk : k < p^m) :
    ((p^m-1).choose k).factorization p=0 := by
  let n := p^m-1
  have kn : k ≤ n := by unfold n; omega
  by_cases zero : n=0
  · have k0 : k=0 := by omega
    simp [← show n=p^m-1 from rfl,zero,k0]
  have lt : n < p^(m+1) := by
    have b : n<p^m := by unfold n; have := pow_pos pr.pos m; omega
    have := double_lt_next_prime_power pr b
    omega
  have l := (Nat.log_lt_iff_lt_pow pr.one_lt zero).mpr lt
  change (n.choose k).factorization p=0
  rw [Nat.factorization_choose pr kn l]
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro i ii bad
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp ii
  let a := p^i
  change a ≤ k%a + (n-k)%a at bad
  have r : n%a=a-1 := last_remainder pr (by omega) (by omega)
  have sum := Nat.add_mod k (n-k) a
  rw [show k+(n-k)=n by omega,r] at sum
  have ap : 0<a := pow_pos pr.pos _
  have r1 := Nat.mod_lt k ap
  have r2 := Nat.mod_lt (n-k) ap
  rw [Nat.mod_eq_sub_mod bad,Nat.mod_eq_of_lt (by omega)] at sum
  omega

theorem window_demand_at_last_digits {p m k : ℕ} (pr : p.Prime) (hk : k < p^m) :
    ((p^m-1).descFactorial k).factorization p=k.factorial.factorization p := by
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.factorization_mul (Nat.factorial_ne_zero k) (Nat.choose_pos (by omega)).ne',
    Finsupp.add_apply,choose_at_last_digits pr hk,add_zero]

theorem local_window_feasible {p m k : ℕ} (pr : p.Prime) :
    (∃ n : ℕ, n < p^m ∧ k ≤ n ∧ (n.descFactorial k).factorization p ≤ n.centralBinom.factorization p)
      ↔ k < p^m ∧ k.factorial.factorization p ≤ m := by
  constructor
  · rintro ⟨n,cap,kn,paid⟩
    refine ⟨kn.trans_lt cap,?_⟩
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.factorization_mul (Nat.factorial_ne_zero k) (Nat.choose_pos kn).ne',Finsupp.add_apply] at paid
    exact (Nat.le_add_right _ _).trans (paid.trans (central_below_prime_power pr cap))
  · rintro ⟨short,enough⟩
    have b : p^m-1<p^m := by have := pow_pos pr.pos m; omega
    refine ⟨p^m-1,b,by omega,?_⟩
    rw [window_demand_at_last_digits pr short,central_at_last_digits pr]
    exact enough

end Erdos396PrimeEnvelope

#print axioms Erdos396PrimeEnvelope.central_below_prime_power
#print axioms Erdos396PrimeEnvelope.central_at_last_digits
#print axioms Erdos396PrimeEnvelope.odd_attains_half_power
#print axioms Erdos396PrimeEnvelope.odd_least_endpoint
#print axioms Erdos396PrimeEnvelope.window_demand_at_last_digits
#print axioms Erdos396PrimeEnvelope.local_window_feasible
