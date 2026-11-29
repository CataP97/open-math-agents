import FermatClassification
import SplitCertificates
import PathCertificates
import Mathlib.Data.Nat.Factorization.Basic

/-! Reduce the sparse single-prime core to two bases, conditional on the sparse-core inputs. -/

namespace Erdos1052FermatProgression

open Finset

theorem no_middle_index {v p : ℕ} {S : Finset ℕ} (lo : 6≤v) (hi : v<20) :
    ¬ SeedSupport v p S := by
  have split_or_path : v ∈ ({9,11,12,13,15,18,19}:Finset ℕ) ∨
      v ∈ ({6,7,8,10,14,16,17}:Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact split_or_path.elim seven_split_indices seven_path_indices

theorem fermat_four_prime : (Nat.fermatNumber 4).Prime := by
  change Nat.Prime 65537
  apply prime_from_lucas (g:=3) ({(2,16)} : Finset (ℕ×ℕ))
  · decide +kernel
  · intro f hf
    have eq := Finset.mem_singleton.mp hf
    rw [eq]
    exact Nat.prime_two
  · decide +kernel
  · decide +kernel

theorem two_seed_bases {v p : ℕ} {S : Finset ℕ} (prime : p.Prime) (cap : p<2^38)
    (index : v=4 ∨ 6≤v) (support : SeedSupport v p S) :
    (v=4 ∧ p=65537) ∨ (v=23 ∧ p=167772161) := by
  rcases index with rfl | lo
  · exact Or.inl ⟨rfl, (Nat.prime_dvd_prime_iff_eq prime fermat_four_prime).mp support.core_divides_seed⟩
  · have high : 20≤v := by
      by_contra! small
      exact no_middle_index lo small support
    exact Or.inr (unique_high_candidate high prime cap support.core_mod_three support.core_divides_seed)

theorem sigma_two_prime_powers {a p e : ℕ} (a_pos : 0<a) (e_pos : 0<e)
    (prime : p.Prime) (odd : p≠2) :
    let b := 2^a*p^e
    (∏ q ∈ b.primeFactors, (1+q^b.factorization q)) = (1+2^a)*(1+p^e) := by
  intro b
  have t_ne : (2:ℕ)^a ≠ 0 := by positivity
  have p_ne : p^e ≠ 0 := pow_ne_zero _ prime.ne_zero
  have cp : ¬2∣p^e := fun eq => odd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp
    (Nat.prime_two.dvd_of_dvd_pow eq)).symm
  have ct : ¬p∣(2:ℕ)^a := fun eq => odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp
    (prime.dvd_of_dvd_pow eq))
  have members : b.primeFactors={2,p} := by
    dsimp [b]
    rw [Nat.primeFactors_mul t_ne p_ne, Nat.primeFactors_prime_pow a_pos.ne' Nat.prime_two,
      Nat.primeFactors_prime_pow e_pos.ne' prime]
    simp
  have e2 : b.factorization 2 = a := by
    dsimp [b]
    rw [Nat.factorization_mul t_ne p_ne, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd cp, add_zero]
    simp [Nat.prime_two.factorization_pow]
  have ep : b.factorization p = e := by
    dsimp [b]
    rw [Nat.factorization_mul t_ne p_ne, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd ct, zero_add]
    simp [prime.factorization_pow]
  rw [members, Finset.prod_insert (by simp [odd.symm]), Finset.prod_singleton, e2, ep]

theorem single_prime_core {c : ℕ} (odd : Odd c) (one : c.primeFactors.card=1)
    (power : ∀ p∈c.primeFactors, 2≤c.factorization p) :
    ∃ p e : ℕ, p.Prime ∧ p≠2 ∧ 2≤e ∧ p∈c.primeFactors ∧ c=p^e := by
  obtain ⟨p, single⟩ := Finset.card_eq_one.mp one
  have member : p∈c.primeFactors := by simp [single]
  have base := Nat.mem_primeFactors.mp member
  refine ⟨p, c.factorization p, base.1, fun eq => odd.not_two_dvd_nat (eq ▸ base.2.1),
    power p member, member, ?_⟩
  have factorized := Nat.prod_primeFactors_pow_factorization odd.pos.ne'
  simpa [single] using factorized

private theorem fermat_mod_three {v : ℕ} (positive : 0<v) : Nat.fermatNumber v % 3 = 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  rw [Nat.fermatNumber, show (2:ℕ)^(k+1)=2*2^k from pow_succ' 2 k, pow_mul]
  change (4^(2^k)+1)%3=2
  rw [Nat.add_mod, Nat.pow_mod]
  simp

theorem seed_support_from_balance {a v m p e : ℕ} {S : Finset ℕ}
    (large : 2≤v) (ha : a=2^v*m) (m_odd : Odd m)
    (p_prime : p.Prime) (simple_primes : ∀ q∈S, q.Prime)
    (only_five : ∀ q∈S, q%3=2 → q=5)
    (balance : ((1+2^a)*(1+p^e))*(∏ s ∈ S, (1+s)) = (2*(2^a*p^e))*(∏ s ∈ S,s)) :
    SeedSupport v p S := by
  have source {r : ℕ} (prime : r.Prime) (odd : r≠2)
      (div : r ∣ ((1+2^a)*(1+p^e))*(∏ s∈S, (1+s))) : r=p ∨ r∈S := by
    by_cases eq : r=p
    · exact Or.inl eq
    · have not_two : ¬r∣2 := fun d => odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d)
      have not_p : ¬r∣p := fun dp => eq ((Nat.prime_dvd_prime_iff_eq prime p_prime).mp dp)
      rw [balance] at div
      have ordinary : r ∣ ∏ s∈S,s := (prime.dvd_mul.mp div).resolve_left (by
        simp only [prime.dvd_mul, not_or]
        exact ⟨not_two, fun h => not_two (prime.dvd_of_dvd_pow h), fun h => not_p (prime.dvd_of_dvd_pow h)⟩)
      obtain ⟨s, mem, d⟩ := (prime.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp ordinary
      have same := (Nat.prime_dvd_prime_iff_eq prime (simple_primes s mem)).mp d
      exact Or.inr (same.symm ▸ mem)
  have seed_lift : Nat.fermatNumber v ∣ 1+2^a := by
    have div := m_odd.nat_add_dvd_pow_add_pow (2^(2^v) : ℕ) 1
    rw [one_pow, ← pow_mul, ← ha] at div
    simpa [Nat.fermatNumber, Nat.add_comm] using div
  have seed_covered (r : ℕ) (prime : r.Prime) (d : r ∣ Nat.fermatNumber v) : r=p ∨ r∈S := by
    have not_two : r≠2 := fun eq => (Nat.odd_fermatNumber v).not_two_dvd_nat (eq ▸ d)
    exact source prime not_two (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (d.trans seed_lift) _) _)
  obtain ⟨r, prime, dvd, res⟩ := prime_factor_two_mod_three (fermat_mod_three (by omega : 0<v))
  have same : r=p := (seed_covered r prime dvd).resolve_right fun mem =>
    five_not_in_seed large (only_five r mem res ▸ dvd)
  refine ⟨same ▸ res, same ▸ dvd, seed_covered, only_five, ?_⟩
  intro s mem q qp qodd shift
  have supply : q ∣ 1+s := by simpa only [Nat.add_comm] using shift
  have div := supply.trans (Finset.dvd_prod_of_mem (fun z : ℕ => 1+z) mem)
  exact source qp qodd (dvd_mul_of_dvd_right div _)

theorem sparse_single_core_two_bases {a v m c : ℕ} {S : Finset ℕ}
    (a_pos : 0<a) (odd_core : Odd c) (repeated : ∀ p∈c.primeFactors, 2≤c.factorization p)
    (one : c.primeFactors.card=1) (ha : a=2^v*m) (m_odd : Odd m)
    (index : v=4 ∨ 6≤v) (small_core_primes : ∀ p∈c.primeFactors, p<2^38)
    (simple_primes : ∀ q∈S, q.Prime) (only_five : ∀ q∈S, q%3=2 → q=5)
    (balance : let b := 2^a*c
      (∏ q∈b.primeFactors, (1+q^b.factorization q))*(∏ s∈S,(1+s)) = (2*b)*(∏ s∈S,s)) :
    (v=4 ∧ ∃ e≥2, c=65537^e) ∨ (v=23 ∧ ∃ e≥2, c=167772161^e) := by
  obtain ⟨p,e,prime,odd,power,member,eq⟩ := single_prime_core odd_core one repeated
  have revised : ((1+2^a)*(1+p^e))*(∏ s∈S,(1+s)) = (2*(2^a*p^e))*(∏ s∈S,s) := by
    rw [eq] at balance
    rw [← sigma_two_prime_powers a_pos (by omega : 0<e) prime odd]
    exact balance
  have support := seed_support_from_balance (by rcases index with rfl | h <;> omega)
    ha m_odd prime simple_primes only_five revised
  rcases two_seed_bases prime (small_core_primes p member) index support with ⟨hv,hp⟩ | ⟨hv,hp⟩
  · exact Or.inl ⟨hv,e,power,by rw [eq,hp]⟩
  · exact Or.inr ⟨hv,e,power,by rw [eq,hp]⟩

end Erdos1052FermatProgression

#print axioms Erdos1052FermatProgression.no_middle_index
#print axioms Erdos1052FermatProgression.fermat_four_prime
#print axioms Erdos1052FermatProgression.two_seed_bases
#print axioms Erdos1052FermatProgression.sigma_two_prime_powers
#print axioms Erdos1052FermatProgression.single_prime_core
#print axioms Erdos1052FermatProgression.seed_support_from_balance
#print axioms Erdos1052FermatProgression.sparse_single_core_two_bases
