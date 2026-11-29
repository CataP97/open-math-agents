import TowerPrime
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FinCases

/-! Distinct exponent towers give distinct forced odd support primes. -/

namespace Erdos1052ThreeExponentTowers

open Finset

def smallExcluded : Finset ℕ := {3,5,7,11,13,17,19}

def vetoedResidues : Finset ℕ :=
  {6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39}

theorem large_prime_of_restriction {p u : ℕ} (hu : Odd u)
    (hAvoid : ∀ q ∈ smallExcluded, ¬q∣u) (hp : p.Prime) (hd : p∣u) :
    23 ≤ p := by
  by_contra! h
  have hTable : ∀ i : Fin 23, i.val.Prime → i.val ∈ insert 2 smallExcluded := by decide
  rcases mem_insert.mp (hTable ⟨p,h⟩ hp) with H | H
  · exact (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr (H ▸ hd))
  · exact hAvoid p H hd

/-- On the registered odd-u branch, every entry of the e₃ residue veto
already follows from the restrictions on u. -/
theorem exponent_vetoes_follow {u : ℕ} (hu : Odd u)
    (hAvoid : ∀ q ∈ smallExcluded, ¬q∣u) :
    ∀ d ∈ vetoedResidues, (2*u)%(2*d) ≠ d := by
  intro d hd hdEq
  have h2 := Nat.odd_iff.mp hu
  have h3 := hAvoid 3 (by decide)
  have h5 := hAvoid 5 (by decide)
  have h7 := hAvoid 7 (by decide)
  have h11 := hAvoid 11 (by decide)
  have h13 := hAvoid 13 (by decide)
  have h17 := hAvoid 17 (by decide)
  have h19 := hAvoid 19 (by decide)
  simp only [Nat.dvd_iff_mod_eq_zero] at h3 h5 h7 h11 h13 h17 h19
  unfold vetoedResidues at hd
  fin_cases hd <;> norm_num at hdEq <;> omega

private theorem same_label_of_power {p q i j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : p^(i+1)=q^(j+1)) : p=q ∧ i=j := by
  have hd : p∣q^(j+1) := h ▸ dvd_pow_self p (Nat.succ_ne_zero i)
  rcases (Nat.dvd_prime hq).mp (hp.dvd_of_dvd_pow hd) with h1 | hq'
  · exact (hp.ne_one h1).elim
  · subst q
    exact ⟨rfl, Nat.succ.inj ((pow_right_injective₀ hp.pos hp.ne_one) h)⟩

theorem forced_tower_count {u : ℕ} (hu : Odd u) (hAvoid : ∀ q ∈ smallExcluded, ¬q∣u) :
    1 + (∑ l ∈ u.primeFactors, u.factorization l) ≤
      ((9^u+1).primeFactors.erase 2).card := by
  classical
  let indices := u.primeFactors.sigma (fun l => range (u.factorization l))
  let primes := (9^u+1).primeFactors.erase 2
  have hFind (z : Σ _l : ℕ, ℕ) (hz : z∈indices) :
      ∃ p ∈ primes.erase 5, orderOf (3 : ZMod p) = 4*z.1^(z.2+1) := by
    obtain ⟨hL,hJ⟩ := mem_sigma.mp hz
    obtain ⟨hl, hld, _⟩ := Nat.mem_primeFactors.mp hL
    have hBig := large_prime_of_restriction hu hAvoid hl hld
    obtain ⟨p,hp,hp₂,hp₅,hDiv,hOrder⟩ := forced_tower_label hl (by omega) z.2
    have hPow := (hl.pow_dvd_iff_le_factorization hu.pos.ne').mpr
      (Nat.succ_le_of_lt (mem_range.mp hJ))
    obtain ⟨m, hm⟩ := hPow
    have hOddM : Odd m := Nat.Odd.of_mul_right (hm ▸ hu)
    have hTransfer : 9^(z.1^(z.2+1))+1 ∣ 9^u+1 := by
      simpa only [one_pow, ←pow_mul, ←hm] using
        hOddM.nat_add_dvd_pow_add_pow (x := 9^(z.1^(z.2+1))) (y := 1)
    have hpMem := Nat.mem_primeFactors.mpr ⟨hp,hDiv.trans hTransfer,Nat.succ_ne_zero _⟩
    exact ⟨p,mem_erase.mpr ⟨hp₅,mem_erase.mpr ⟨hp₂.ne',hpMem⟩⟩,hOrder⟩
  let f (z : Σ _l : ℕ, ℕ) :=
    if hz : z∈indices then Classical.choose (hFind z hz) else 2
  have hResult (z : Σ _l : ℕ, ℕ) (hz : z∈indices) :
      f z∈primes.erase 5 ∧ orderOf (3 : ZMod (f z)) = 4*z.1^(z.2+1) := by
    have hF : f z = Classical.choose (hFind z hz) := dif_pos hz
    rw [hF]
    exact Classical.choose_spec (hFind z hz)
  have hCount : indices.card ≤ (primes.erase 5).card := by
    apply card_le_card_of_injOn f (fun z hz => (hResult z hz).1)
    intro z hz z' hz' hEq
    have hA := (hResult z hz).2
    have hB := (hResult z' hz').2
    have hOrd : orderOf (3 : ZMod (f z)) = orderOf (3 : ZMod (f z')) := by rw [hEq]
    have hE : z.1^(z.2+1)=z'.1^(z'.2+1) := by
      have h := hA.symm.trans (hOrd.trans hB)
      omega
    have hp := Nat.prime_of_mem_primeFactors (mem_sigma.mp hz).1
    have hq := Nat.prime_of_mem_primeFactors (mem_sigma.mp hz').1
    obtain ⟨p,i⟩ := z
    obtain ⟨q,j⟩ := z'
    obtain ⟨rfl,rfl⟩ := same_label_of_power hp hq hE
    rfl
  have hDivFive : 5∣9^u+1 := by
    have hTen : 10∣9^u+1 := by
      simpa only [one_pow] using hu.nat_add_dvd_pow_add_pow (x := 9) (y := 1)
    exact (by decide : 5∣10).trans hTen
  have hFive : 5 ∈ primes := mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨Nat.prime_five,hDivFive,Nat.succ_ne_zero _⟩⟩
  rw [card_erase_of_mem hFive] at hCount
  have hAtLeastOne := card_pos.mpr ⟨5,hFive⟩
  rw [show indices.card = ∑ l ∈ u.primeFactors, u.factorization l by simp [indices, card_sigma]] at hCount
  exact show 1+(∑ l ∈ u.primeFactors, u.factorization l) ≤ primes.card by omega

#print axioms exponent_vetoes_follow
#print axioms forced_tower_count

end Erdos1052ThreeExponentTowers
