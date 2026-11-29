import Mathlib

/-! Enumerating squarefree divisors whose largest prime factor exceeds a threshold. -/

namespace Erdos1052BinaryLayers

open Finset

private def largeSubsets (m B : ℕ) : Finset (Finset ℕ) :=
  m.primeFactors.powerset \ (m.primeFactors.filter (· ≤ B)).powerset

def largeIndices (m B : ℕ) : Finset ℕ :=
  (largeSubsets m B).image (fun s => ∏ p∈s, p)

private theorem subset_primes {m B : ℕ} {s : Finset ℕ} (hs : s∈largeSubsets m B) :
    s ⊆ m.primeFactors :=
  mem_powerset.mp (mem_sdiff.mp hs).1

theorem mem_largeIndices {m B d : ℕ} (hd : d∈largeIndices m B) :
    d∣m ∧ Squarefree d ∧ ∃ ell, ell.Prime ∧ ell∣d ∧ B<ell ∧
      ∀ q : ℕ, q.Prime → q∣d → q ≤ ell := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
  have hsub := subset_primes hs
  have hp (p : ℕ) (h : p∈s) := Nat.prime_of_mem_primeFactors (hsub h)
  have hF := Nat.primeFactors_prod hp
  have hDiv : (∏ p∈s, p)∣m :=
    (prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd m)
  have hSq : Squarefree (∏ p∈s, p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hP q hQ hpq => Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hp p hP) (hp q hQ)).mpr hpq))
      (fun p hP => (hp p hP).squarefree)
  have hNot : ¬s ⊆ m.primeFactors.filter (· ≤ B) := fun hn =>
    (mem_sdiff.mp hs).2 (mem_powerset.mpr hn)
  obtain ⟨r,hr,hrNot⟩ := Finset.not_subset.mp hNot
  have hrB : B<r := Nat.lt_of_not_ge (fun h => hrNot (mem_filter.mpr ⟨hsub hr,h⟩))
  let ell := s.max' ⟨r,hr⟩
  have hEll : ell∈s := max'_mem _ _
  refine ⟨hDiv,hSq,ell,hp ell hEll,dvd_prod_of_mem _ hEll,hrB.trans_le (le_max' _ r hr),?_⟩
  intro q hq hqd
  have hqF := Nat.mem_primeFactors.mpr ⟨hq,hqd,hSq.ne_zero⟩
  rw [hF] at hqF
  exact le_max' _ q hqF

theorem card_largeIndices (m B : ℕ) :
    (largeIndices m B).card =
      2^m.primeFactors.card - 2^(m.primeFactors.filter (· ≤ B)).card := by
  have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p∈s, p) (largeSubsets m B : Set (Finset ℕ)) := by
    intro s hs t ht h
    have hsF := Nat.primeFactors_prod (s:=s)
      (fun p hp => Nat.prime_of_mem_primeFactors (subset_primes hs hp))
    have htF := Nat.primeFactors_prod (s:=t)
      (fun p hp => Nat.prime_of_mem_primeFactors (subset_primes ht hp))
    exact hsF.symm.trans ((congrArg Nat.primeFactors h).trans htF)
  unfold largeIndices
  rw [Finset.card_image_of_injOn hinj]
  unfold largeSubsets
  rw [Finset.card_sdiff_of_subset (powerset_mono.mpr (filter_subset _ _)),card_powerset,card_powerset]

#print axioms mem_largeIndices
#print axioms card_largeIndices

end Erdos1052BinaryLayers
