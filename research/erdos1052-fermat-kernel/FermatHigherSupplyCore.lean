import FermatKernelCapacityBase
import FermatCrossSupply

/-! Joint supply from simple Fermat factors in branches with a small repeated prime. -/

namespace Erdos1052FermatHigher

open Finset Erdos1052FermatKernel Erdos1052FermatCrossSupply

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Supply to the tracked primes from odd components outside the tracked set. -/
def outsideSupply (n : ℕ) (U : Finset ℕ) : ℕ :=
  ∑ p ∈ U, ∑ q ∈ (n.primeFactors.erase 2) \ U, (component n q).factorization p

def internalSupply (n : ℕ) (U : Finset ℕ) : ℕ :=
  ∑ p ∈ U, ∑ q ∈ U, (component n q).factorization p

def totalDemand (n : ℕ) (U : Finset ℕ) : ℕ :=
  ∑ p ∈ U, n.factorization p

/-- A seed prime whose initial multiplicity is one and whose later
stages can be counted using the repeated-prime budget. -/
structure Seed (b p : ℕ) : Prop where
  prime : p.Prime
  odd : p ≠ 2
  mod_three : p % 3 = 2
  factor : p ∣ 2^b+1
  not_square_factor : ¬p^2 ∣ 2^b+1
  coprime : b.Coprime p

private theorem odd_subset_of_kernel {n : ℕ} {S U : Finset ℕ}
    (hn : n ≠ 0) (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hU : U ⊆ S) : U ⊆ n.primeFactors.erase 2 := by
  intro p hp
  obtain ⟨hP,hOdd,hD⟩ := (hS p).mp (hU hp)
  exact mem_erase.mpr ⟨hOdd,Nat.mem_primeFactors.mpr
    ⟨hP,(dvd_pow_self _ two_ne_zero).trans hD,hn⟩⟩

/-- The even component supplies at most one less than the repeated-prime
budget, jointly across the tracked seeds. -/
theorem demand_le_joint_supply {n b M : ℕ} {S U : Finset ℕ}
    (h : Branch n) (hb : 0 < b) (hb4 : 4 ∣ b) (ha : padicValNat 2 n % (2*b) = b)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) (hU : U ⊆ S)
    (hInfo : ∀ p ∈ U, Seed b p) (hMin : ∀ p ∈ U, M ≤ p)
    (hSmall : ∃ z ∈ S, z < M) :
    totalDemand n U + 1 ≤ S.card + internalSupply n U + outsideSupply n U := by
  have hSlots := seed_slots_sum_with_smaller_member h hb hb4 ha hS hU
    (fun p hp => by
      let s := hInfo p hp
      exact ⟨s.prime,s.odd,s.mod_three,s.factor,s.coprime⟩) hMin hSmall
  have hUodd := odd_subset_of_kernel h.perfect.2.ne' hS hU
  let v (p : ℕ) := padicValNat p (padicValNat 2 n)
  let g (p q : ℕ) := (component n q).factorization p
  have hEach (p : ℕ) (hp : p ∈ U) :
      n.factorization p = 1 + v p + (∑ q ∈ U, g p q) +
        ∑ q ∈ (n.primeFactors.erase 2) \ U, g p q := by
    obtain ⟨hpP,hpOdd,_,hpB,hpSq,hpC⟩ := hInfo p hp
    have he := fermat_seed_supply_balance h.perfect hb ha hpP hpOdd hpB hpC
    rw [initial_seed_valuation_one hpP hpB hpSq] at he
    change _ = 1 + v p + ∑ q ∈ n.primeFactors.erase 2, g p q at he
    rw [← sum_sdiff (f := g p) hUodd] at he
    omega
  have he : totalDemand n U = U.card + (∑ p ∈ U, v p) +
      internalSupply n U + outsideSupply n U := by
    unfold totalDemand internalSupply outsideSupply
    rw [sum_congr rfl hEach]
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,g]
  change (∑ p ∈ U, v p) + U.card + 1 ≤ S.card at hSlots
  omega

theorem self_supply_zero {n p : ℕ} (hp : p.Prime) (he : 0 < n.factorization p) :
    (component n p).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  exact fun hd => hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self _ he.ne')).mpr hd)

/-- Internal supply requires a large exponent on the originating prime.
When such exponents occur, their demand still dominates the possible
supply between the two tracked primes. -/
theorem pair_outside_supply {n R T D p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp4 : 4 ≤ p) (hq4 : 4 ≤ q) (hne : p ≠ q)
    (hpPos : 0 < n.factorization p) (hqPos : 0 < n.factorization q)
    (hDemand : D ≤ totalDemand n {p,q}) (hT : 4*D+8 ≤ 3*T)
    (hBalance : totalDemand n {p,q} + 1 ≤ R + internalSupply n {p,q} + outsideSupply n {p,q})
    (hBasePQ : (q^(p-1)-1).factorization p ≤ 1)
    (hBaseQP : (p^(q-1)-1).factorization q ≤ 1)
    (hPQ : p ∣ q^n.factorization q+1 → T ≤ n.factorization q)
    (hQP : q ∣ p^n.factorization p+1 → T ≤ n.factorization p) :
    D+1 ≤ R + outsideSupply n {p,q} ∧
      (T ≤ totalDemand n {p,q} → 3*T ≤ 4*(R+outsideSupply n {p,q})+4) := by
  let E := totalDemand n {p,q}
  let I := internalSupply n {p,q}
  let X := outsideSupply n {p,q}
  let g (r s : ℕ) := (component n s).factorization r
  have hNot : p ∉ ({q} : Finset ℕ) := by simpa using hne
  have hE : E = n.factorization p + n.factorization q := by
    simp only [E,totalDemand,sum_insert hNot,sum_singleton]
  have hI : I = g p q + g q p := by
    simp only [I,internalSupply,sum_insert hNot,sum_singleton,g,
      self_supply_zero hp hpPos,self_supply_zero hq hqPos,zero_add,add_zero]
  have hDivPQ : ¬p ∣ q := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hDivQP : ¬q ∣ p := fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
  have hScalePQ : 4*g p q ≤ 4+n.factorization q := by
    have hV := component_valuation_le hp (by omega) hq.one_lt hDivPQ hqPos
    have hPV := four_mul_padicValNat_le hp hp4 hqPos
    change g p q ≤ _ at hV
    omega
  have hScaleQP : 4*g q p ≤ 4+n.factorization p := by
    have hV := component_valuation_le hq (by omega) hp.one_lt hDivQP hpPos
    have hPV := four_mul_padicValNat_le hq hq4 hpPos
    change g q p ≤ _ at hV
    omega
  have hZero (hLow : E < T) : I = 0 := by
    have hZPQ : g p q = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      have hh := hPQ (by simpa only [component,Nat.add_comm] using hd)
      omega
    have hZQP : g q p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      have hh := hQP (by simpa only [component,Nat.add_comm] using hd)
      omega
    omega
  change E + 1 ≤ R + I + X at hBalance
  change D ≤ E at hDemand
  change D+1 ≤ R+X ∧ (T ≤ E → 3*T ≤ 4*(R+X)+4)
  constructor
  · by_cases hHigh : T ≤ E
    · omega
    · have := hZero (by omega)
      omega
  · intro hHigh
    omega

theorem paired_seed_outside_supply {n b p q d e T : ℕ} {S : Finset ℕ}
    (h : Branch n) (hb : 0 < b) (hb4 : 4 ∣ b) (ha : padicValNat 2 n % (2*b) = b)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) (hSmall : ∃ z ∈ S, z < 2424833)
    (hP : Seed b p) (hQ : Seed b q) (hne : p ≠ q)
    (hPMin : 2424833 ≤ p) (hQMin : 2424833 ≤ q)
    (hd2 : 2 ≤ d) (he2 : 2 ≤ e) (hd : p^d ∣ n) (he : q^e ∣ n) (hT : 4*(d+e)+8 ≤ 3*T)
    (hBasePQ : (q^(p-1)-1).factorization p ≤ 1)
    (hBaseQP : (p^(q-1)-1).factorization q ≤ 1)
    (hCrossPQ : ∀ f, p ∣ q^f+1 → T ∣ f) (hCrossQP : ∀ f, q ∣ p^f+1 → T ∣ f) :
    d+e+1 ≤ S.card + outsideSupply n {p,q} ∧
      (T ≤ totalDemand n {p,q} → 3*T ≤ 4*(S.card+outsideSupply n {p,q})+4) := by
  have hU : ({p,q} : Finset ℕ) ⊆ S := by
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · exact kernel_mem_of_forced_power hS hP.prime hP.odd hd2 hd
    · obtain rfl := mem_singleton.mp hr
      exact kernel_mem_of_forced_power hS hQ.prime hQ.odd he2 he
  have hInfo (r) (hr : r ∈ ({p,q} : Finset ℕ)) : Seed b r := by
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hP
    · exact hQ
  have hMin (r) (hr : r ∈ ({p,q} : Finset ℕ)) : 2424833 ≤ r := by
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hPMin
    · exact hQMin
  have hBalance := demand_le_joint_supply h hb hb4 ha hS hU hInfo hMin hSmall
  have hDP := (hP.prime.pow_dvd_iff_le_factorization h.perfect.2.ne').mp hd
  have hDQ := (hQ.prime.pow_dvd_iff_le_factorization h.perfect.2.ne').mp he
  have hE : d+e ≤ totalDemand n {p,q} := by
    have hNot : p ∉ ({q} : Finset ℕ) := by simpa using hne
    simpa only [totalDemand,sum_insert hNot,sum_singleton] using Nat.add_le_add hDP hDQ
  have hPPos : 0 < n.factorization p := (by decide : 0 < 2).trans_le (hd2.trans hDP)
  have hQPos : 0 < n.factorization q := (by decide : 0 < 2).trans_le (he2.trans hDQ)
  have hP4 := (by decide : 4 ≤ 2424833).trans hPMin
  have hQ4 := (by decide : 4 ≤ 2424833).trans hQMin
  exact pair_outside_supply hP.prime hQ.prime hP4 hQ4 hne hPPos hQPos hE hT
    hBalance hBasePQ hBaseQP (fun hf => Nat.le_of_dvd hQPos (hCrossPQ _ hf))
    (fun hf => Nat.le_of_dvd hPPos (hCrossQP _ hf))

#print axioms paired_seed_outside_supply
#print axioms demand_le_joint_supply
#print axioms pair_outside_supply

end Erdos1052FermatHigher
