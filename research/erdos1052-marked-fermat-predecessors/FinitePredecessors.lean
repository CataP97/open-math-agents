import UnitaryTrace
import PredecessorPrimes

/-! Exhaust the backward trace for the first two eligible Fermat exponents. -/

namespace Erdos1052FermatSuffix

open Finset Relation Erdos1052PredecessorPrimes

theorem seed_pair {a b c x : ℕ} (bp : b.Prime) (cp : c.Prime)
    (prod : 2^a+1=b*c) (xp : x.Prime) (div : x∣2^a+1) : x=b ∨ x=c := by
  rw [prod,xp.dvd_mul] at div
  exact div.imp (fun h => (Nat.prime_dvd_prime_iff_eq xp bp).mp h)
    (fun h => (Nat.prime_dvd_prime_iff_eq xp cp).mp h)

private theorem prime_at {n p q : ℕ} (pp : p.Prime) (walk : ReflTransGen (Source n) p q) :
    q.Prime := by
  cases walk with
  | refl => exact pp
  | tail _ edge => exact Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase edge.1)

theorem backward_closed {n p q m : ℕ} (pp : p.Prime) (lo : m≤p) (nodes : Finset ℕ)
    (closed : ∀ {u v}, m≤u → u.Prime → u∣v+1 → v∈nodes → u∈nodes)
    (walk : ReflTransGen (Source n) p q) : q∈nodes → p∈nodes := by
  induction walk with
  | refl => exact id
  | tail prev edge ih =>
    intro h
    exact ih (closed (lo.trans (source_walk_monotone pp.pos prev)) (prime_at pp prev) edge.2.2.1 h)

theorem no_marked_64 {z p q : ℕ} (zp : z.Prime) (zm : z%24=17) (zd : z∣2^64+1)
    (qp : q.Prime) (qd : q∣2^64+1) (plo : 4*z-1≤p) (pq : p≤q) : False := by
  have prod : 2^64+1=274177*67280421310721 := by decide +kernel
  have zopt := seed_pair prime_274177 prime_67280421310721 prod zp zd
  have qopt := seed_pair prime_274177 prime_67280421310721 prod qp qd
  rcases zopt with hs|hs
  · rw [hs] at zm
    norm_num at zm
  rcases qopt with eq|eq <;> omega

private abbrev f7Low : ℕ := 59649589127497217
private abbrev f7High : ℕ := 5704689200685129054721
private abbrev f7Prev : ℕ := 407477800048937789623
private def f7Nodes : Finset ℕ := {f7High,f7Prev}

private theorem f7_closed {u v : ℕ} (lo : 4*f7Low-1≤u) (up : u.Prime)
    (div : u∣v+1) (mem : v∈f7Nodes) : u∈f7Nodes := by
  have small (w : ℕ) (wpos : 0<w) (wl : w<4*f7Low-1) (dw : u∣w) : False :=
    (Nat.not_le_of_lt wl) (lo.trans (Nat.le_of_dvd wpos dw))
  simp only [f7Nodes,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · rw [show f7High+1=14*f7Prev by decide +kernel,up.dvd_mul] at div
    rcases div with tiny|full
    · exact (small 14 (by decide) (by decide) tiny).elim
    · have eq := (Nat.prime_dvd_prime_iff_eq up prime_407477800048937789623).mp full
      simp [f7Nodes,eq]
  · rw [show f7Prev+1=8*59*71699*12040620145783 by decide +kernel] at div
    simp only [up.dvd_mul] at div
    rcases div with (((h|h)|h)|h)
    · exact (small 8 (by decide) (by decide) h).elim
    · exact (small 59 (by decide) (by decide) h).elim
    · exact (small 71699 (by decide) (by decide) h).elim
    · exact (small 12040620145783 (by decide) (by decide) h).elim

set_option maxRecDepth 10000 in
theorem no_marked_128 {n z p q : ℕ} (zp : z.Prime) (zm : z%24=17) (zd : z∣2^128+1)
    (qp : q.Prime) (qd : q∣2^128+1) (plo : 4*z-1≤p) (first : Source n z p)
    (walk : ReflTransGen (Source n) p q) : False := by
  have prod : 2^128+1=f7Low*f7High := by decide +kernel
  have zopt := seed_pair prime_59649589127497217 prime_5704689200685129054721 prod zp zd
  have qopt := seed_pair prime_59649589127497217 prime_5704689200685129054721 prod qp qd
  have zlow : z=f7Low := zopt.resolve_right (fun eq => by
    rw [eq] at zm
    exact (by decide : f7High%24≠17) zm)
  subst z
  have pp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase first.1)
  have pq := source_walk_monotone pp.pos walk
  have qhigh : q=f7High := qopt.resolve_left (fun eq => by
    rw [eq] at pq
    exact (by decide : ¬4*f7Low-1≤f7Low) (plo.trans pq))
  have last : q∈f7Nodes := by simp [f7Nodes,qhigh]
  have marked := backward_closed pp plo f7Nodes (fun h p d m => f7_closed h p d m) walk last
  have impossible := first.2.2.1
  simp only [f7Nodes,Finset.mem_insert,Finset.mem_singleton] at marked
  rcases marked with eq|eq
  · exact (by decide +kernel : ¬f7Low∣f7High+1) (eq ▸ impossible)
  · exact (by decide +kernel : ¬f7Low∣f7Prev+1) (eq ▸ impossible)

end Erdos1052FermatSuffix

#print axioms Erdos1052FermatSuffix.no_marked_64
#print axioms Erdos1052FermatSuffix.no_marked_128
