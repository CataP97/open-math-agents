import FinitePredecessors
import LargePredecessorPrimes

/-! The three-node predecessor calculation for the next Fermat exponent. -/

namespace Erdos1052FermatSuffix

open Finset Relation Erdos1052LargePredecessorPrimes

private abbrev f8Low : ℕ := 1238926361552897
private abbrev f8High : ℕ := 93461639715357977769163558199606896584051237541638188580280321
private abbrev f8First : ℕ := 6858383112618019943789085627966716441736433191317
private abbrev f8Second : ℕ := 13793476527666135489124403358859
private def f8Nodes : Finset ℕ := {f8High,f8First,f8Second}

private theorem f8_closed {u v : ℕ} (lo : 4*f8Low-1≤u) (up : u.Prime)
    (div : u∣v+1) (mem : v∈f8Nodes) : u∈f8Nodes := by
  have small (w : ℕ) (wpos : 0<w) (wl : w<4*f8Low-1) (dw : u∣w) : False :=
    (Nat.not_le_of_lt wl) (lo.trans (Nat.le_of_dvd wpos dw))
  simp only [f8Nodes,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl
  · rw [show f8High+1=13627357670266*f8First by decide +kernel,up.dvd_mul] at div
    rcases div with tiny|full
    · exact (small 13627357670266 (by decide) (by decide) tiny).elim
    · have eq := (Nat.prime_dvd_prime_iff_eq up
        prime_6858383112618019943789085627966716441736433191317).mp full
      simp [f8Nodes,eq]
  · rw [show f8First+1=(6*151*1899797)*288876761*f8Second by decide +kernel] at div
    simp only [up.dvd_mul] at div
    rcases div with (((h|h)|h)|h)|h
    · exact (small 6 (by decide) (by decide) h).elim
    · exact (small 151 (by decide) (by decide) h).elim
    · exact (small 1899797 (by decide) (by decide) h).elim
    · exact (small 288876761 (by decide) (by decide) h).elim
    · have eq := (Nat.prime_dvd_prime_iff_eq up
        prime_13793476527666135489124403358859).mp h
      simp [f8Nodes,eq]
  · rw [show f8Second+1=20*421565335838513*1635983245661111 by decide +kernel] at div
    simp only [up.dvd_mul] at div
    rcases div with ((h|h)|h)
    · exact (small 20 (by decide) (by decide) h).elim
    · exact (small 421565335838513 (by decide) (by decide) h).elim
    · exact (small 1635983245661111 (by decide) (by decide) h).elim

set_option maxRecDepth 10000 in
theorem no_marked_256 {n z p q : ℕ} (zp : z.Prime) (zm : z%24=17) (zd : z∣2^256+1)
    (qp : q.Prime) (qd : q∣2^256+1) (plo : 4*z-1≤p) (first : Source n z p)
    (walk : ReflTransGen (Source n) p q) : False := by
  have prod : 2^256+1=f8Low*f8High := by decide +kernel
  have primeLow := prime_1238926361552897
  have primeHigh := prime_93461639715357977769163558199606896584051237541638188580280321
  have zopt := seed_pair primeLow primeHigh prod zp zd
  have qopt := seed_pair primeLow primeHigh prod qp qd
  have zlow : z=f8Low := zopt.resolve_right (fun eq => by
    rw [eq] at zm
    exact (by decide : f8High%24≠17) zm)
  subst z
  have pp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase first.1)
  have pq := source_walk_monotone pp.pos walk
  have qhigh : q=f8High := qopt.resolve_left (fun eq => by
    rw [eq] at pq
    exact (by decide : ¬4*f8Low-1≤f8Low) (plo.trans pq))
  have last : q∈f8Nodes := by simp [f8Nodes,qhigh]
  have marked := backward_closed pp plo f8Nodes (fun h p d m => f8_closed h p d m) walk last
  have impossible := first.2.2.1
  simp only [f8Nodes,Finset.mem_insert,Finset.mem_singleton] at marked
  rcases marked with eq|eq|eq
  · exact (by decide +kernel : ¬f8Low∣f8High+1) (eq ▸ impossible)
  · exact (by decide +kernel : ¬f8Low∣f8First+1) (eq ▸ impossible)
  · exact (by decide +kernel : ¬f8Low∣f8Second+1) (eq ▸ impossible)

theorem marked_fermat_exponent_ge_512 {n a z p q : ℕ}
    (amin : 64≤a) (aform : ordCompl[2] a=1)
    (zp : z.Prime) (zm : z%24=17) (zd : z∣2^a+1)
    (qp : q.Prime) (qd : q∣2^a+1) (plo : 4*z-1≤p) (first : Source n z p)
    (walk : ReflTransGen (Source n) p q) : 512≤a := by
  let k := a.factorization 2
  have h := Nat.ordProj_mul_ordCompl_eq_self a 2
  rw [aform,mul_one] at h
  change 2^k=a at h
  have ppos : 1≤p := by have := zp.two_le; omega
  have pq := source_walk_monotone ppos walk
  have k6 : 6≤k := by
    by_contra! small
    have bound := pow_le_pow_right₀ (by decide : (1:ℕ)≤2) (show k≤5 by omega)
    rw [h] at bound
    norm_num at bound
    omega
  by_contra! low
  have k8 : k≤8 := by
    by_contra! big
    have bound := pow_le_pow_right₀ (by decide : (1:ℕ)≤2) (show 9≤k by omega)
    rw [h] at bound
    norm_num at bound
    omega
  have options : k=6 ∨ k=7 ∨ k=8 := by omega
  rcases options with hk|hk|hk
  · rw [hk] at h
    have av : a=64 := h.symm
    simpa only [av] using no_marked_64 zp zm (by simpa only [av] using zd)
      qp (by simpa only [av] using qd) plo pq
  · rw [hk] at h
    have av : a=128 := h.symm
    exact no_marked_128 zp zm (by simpa only [av] using zd)
      qp (by simpa only [av] using qd) plo first walk
  · rw [hk] at h
    have av : a=256 := h.symm
    exact no_marked_256 zp zm (by simpa only [av] using zd)
      qp (by simpa only [av] using qd) plo first walk

end Erdos1052FermatSuffix

#print axioms Erdos1052FermatSuffix.no_marked_256
#print axioms Erdos1052FermatSuffix.marked_fermat_exponent_ge_512
