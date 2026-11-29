import FermatSuccessors
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar

/-! Modular certificates for the new symbolic Fermat families. -/

namespace Erdos1052Fermat764

open Finset

private theorem dvd_of_negative_power {p d : ℕ} (h : (2:ZMod p)^d = -1) :
    p ∣ 2^d+1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simp [h]

theorem exclude_34 {n t : ℕ} (h : Branch n t) (hThree : n.factorization 3 % 8=4) 
    (hDiv : 34∣t) : ¬(fermat t).Prime := by
  intro hf
  have source_41 := fixed_prime_41 h hThree
  have hPeriod_262147 : 34∣t := hDiv
  have hBase_262147 : (262147:ℕ)∣2^131073+1 :=
    dvd_of_negative_power (by reduce_mod_char)
  have source_262147 := first_source (d := 131073) h hf hPeriod_262147
    (by norm_num : (262147:ℕ).Prime) (by decide)
    (by norm_num [Nat.ModEq]) hBase_262147
  have source_65537 := simple_successor h source_262147 (by decide) (by decide)
    (by norm_num : (65537:ℕ).Prime) (by decide) (by decide)
  have source_331 := simple_successor h source_65537 (by decide) (by decide)
    (by norm_num : (331:ℕ).Prime) (by decide) (by decide)
  have source_83 := simple_successor h source_331 (by decide) (by decide)
    (by norm_num : (83:ℕ).Prime) (by decide) (by decide)
  exact simple_collision h source_41 source_83 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (7:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem exclude_47 {n t : ℕ} (h : Branch n t) (hThree : n.factorization 3 % 8=4) 
    (hDiv : 47∣t) : ¬(fermat t).Prime := by
  intro hf
  have source_41 := fixed_prime_41 h hThree
  have hPeriod_153443 : 47∣t := hDiv
  have hBase_153443 : (153443:ℕ)∣2^4513+1 :=
    dvd_of_negative_power (by reduce_mod_char)
  have source_153443 := first_source (d := 4513) h hf hPeriod_153443
    (by norm_num : (153443:ℕ).Prime) (by decide)
    (by norm_num [Nat.ModEq]) hBase_153443
  have source_673 := simple_successor h source_153443 (by decide) (by decide)
    (by norm_num : (673:ℕ).Prime) (by decide) (by decide)
  have source_337 := simple_successor h source_673 (by decide) (by decide)
    (by norm_num : (337:ℕ).Prime) (by decide) (by decide)
  have source_13 := simple_successor h source_337 (by decide) (by decide)
    (by norm_num : (13:ℕ).Prime) (by decide) (by decide)
  exact simple_collision h source_41 source_13 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (7:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem exclude_74 {n t : ℕ} (h : Branch n t) (hThree : n.factorization 3 % 8=4) 
    (hDiv : 74∣t) : ¬(fermat t).Prime := by
  intro hf
  have source_41 := fixed_prime_41 h hThree
  have hPeriod_247531 : 74∣t := hDiv
  have hBase_247531 : (247531:ℕ)∣2^669+1 :=
    dvd_of_negative_power (by reduce_mod_char)
  have source_247531 := first_source (d := 669) h hf hPeriod_247531
    (by norm_num : (247531:ℕ).Prime) (by decide)
    (by norm_num [Nat.ModEq]) hBase_247531
  have source_3257 := simple_successor h source_247531 (by decide) (by decide)
    (by norm_num : (3257:ℕ).Prime) (by decide) (by decide)
  have source_181 := simple_successor h source_3257 (by decide) (by decide)
    (by norm_num : (181:ℕ).Prime) (by decide) (by decide)
  exact simple_collision h source_41 source_181 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (7:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem exclude_82 {n t : ℕ} (h : Branch n t) (hThree : n.factorization 3 % 8=4) 
    (hDiv : 82∣t) : ¬(fermat t).Prime := by
  intro hf
  have source_41 := fixed_prime_41 h hThree
  have hPeriod_1163 : 82∣t := hDiv
  have hBase_1163 : (1163:ℕ)∣2^83+1 :=
    dvd_of_negative_power (by reduce_mod_char)
  have source_1163 := first_source (d := 83) h hf hPeriod_1163
    (by norm_num : (1163:ℕ).Prime) (by decide)
    (by norm_num [Nat.ModEq]) hBase_1163
  have source_97 := simple_successor h source_1163 (by decide) (by decide)
    (by norm_num : (97:ℕ).Prime) (by decide) (by decide)
  exact simple_collision h source_41 source_97 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (7:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem exclude_86 {n t : ℕ} (h : Branch n t) 
    (hDiv : 86∣t) : ¬(fermat t).Prime := by
  intro hf
  have hPeriod_43963 : 86∣t := hDiv
  have hBase_43963 : (43963:ℕ)∣2^1293+1 :=
    dvd_of_negative_power (by reduce_mod_char)
  have source_43963 := first_source (d := 1293) h hf hPeriod_43963
    (by norm_num : (43963:ℕ).Prime) (by decide)
    (by norm_num [Nat.ModEq]) hBase_43963
  have source_29 := simple_successor h source_43963 (by decide) (by decide)
    (by norm_num : (29:ℕ).Prime) (by decide) (by decide)
  have source_379 := simple_successor h source_43963 (by decide) (by decide)
    (by norm_num : (379:ℕ).Prime) (by decide) (by decide)
  exact simple_collision h source_29 source_379 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (5:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem exclude_106 {n t : ℕ} (h : Branch n t) (hThree : n.factorization 3 % 8=4) 
    (hDiv : 106∣t) : ¬(fermat t).Prime := by
  intro hf
  have source_41 := fixed_prime_41 h hThree
  have hPeriod_643 : 106∣t := hDiv
  have hBase_643 : (643:ℕ)∣2^107+1 :=
    dvd_of_negative_power (by reduce_mod_char)
  have source_643 := first_source (d := 107) h hf hPeriod_643
    (by norm_num : (643:ℕ).Prime) (by decide)
    (by norm_num [Nat.ModEq]) hBase_643
  exact simple_collision h source_41 source_643 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (7:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem exclude_111 {n t : ℕ} (h : Branch n t) (hThree : n.factorization 3 % 8=4) 
    (hDiv : 111∣t) : ¬(fermat t).Prime := by
  intro hf
  have source_41 := fixed_prime_41 h hThree
  have hPeriod_502643 : 111∣t := hDiv
  have hBase_502643 : (502643:ℕ)∣2^1561+1 :=
    dvd_of_negative_power (by reduce_mod_char)
  have source_502643 := first_source (d := 1561) h hf hPeriod_502643
    (by norm_num : (502643:ℕ).Prime) (by decide)
    (by norm_num [Nat.ModEq]) hBase_502643
  have source_41887 := simple_successor h source_502643 (by decide) (by decide)
    (by norm_num : (41887:ℕ).Prime) (by decide) (by decide)
  exact simple_collision h source_41 source_41887 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (7:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem exclude_123 {n t : ℕ} (h : Branch n t) 
    (hDiv : 123∣t) : ¬(fermat t).Prime := by
  intro hf
  have hPeriod_187139 : 123∣t := hDiv
  have hBase_187139 : (187139:ℕ)∣2^93569+1 :=
    dvd_of_negative_power (by reduce_mod_char)
  have source_187139 := first_source (d := 93569) h hf hPeriod_187139
    (by norm_num : (187139:ℕ).Prime) (by decide)
    (by norm_num [Nat.ModEq]) hBase_187139
  have source_3119 := simple_successor h source_187139 (by decide) (by decide)
    (by norm_num : (3119:ℕ).Prime) (by decide) (by decide)
  exact simple_collision h source_187139 source_3119 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (5:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem exclude_131 {n t : ℕ} (h : Branch n t) 
    (hDiv : 131∣t) : ¬(fermat t).Prime := by
  intro hf
  have hPeriod_1579 : 131∣t := hDiv
  have hBase_1579 : (1579:ℕ)∣2^263+1 :=
    dvd_of_negative_power (by reduce_mod_char)
  have source_1579 := first_source (d := 263) h hf hPeriod_1579
    (by norm_num : (1579:ℕ).Prime) (by decide)
    (by norm_num [Nat.ModEq]) hBase_1579
  have source_79 := simple_successor h source_1579 (by decide) (by decide)
    (by norm_num : (79:ℕ).Prime) (by decide) (by decide)
  exact simple_collision h source_1579 source_79 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (5:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem exclude_146 {n t : ℕ} (h : Branch n t) 
    (hDiv : 146∣t) : ¬(fermat t).Prime := by
  intro hf
  have hPeriod_13171 : 146∣t := hDiv
  have hBase_13171 : (13171:ℕ)∣2^1317+1 :=
    dvd_of_negative_power (by reduce_mod_char)
  have source_13171 := first_source (d := 1317) h hf hPeriod_13171
    (by norm_num : (13171:ℕ).Prime) (by decide)
    (by norm_num [Nat.ModEq]) hBase_13171
  have source_89 := simple_successor h source_13171 (by decide) (by decide)
    (by norm_num : (89:ℕ).Prime) (by decide) (by decide)
  have source_37 := simple_successor h source_13171 (by decide) (by decide)
    (by norm_num : (37:ℕ).Prime) (by decide) (by decide)
  have source_19 := simple_successor h source_37 (by decide) (by decide)
    (by norm_num : (19:ℕ).Prime) (by decide) (by decide)
  exact simple_collision h source_89 source_19 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (5:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem exclude_158 {n t : ℕ} (h : Branch n t) 
    (hDiv : 158∣t) : ¬(fermat t).Prime := by
  intro hf
  have hPeriod_64489 : 158∣t := hDiv
  have hBase_64489 : (64489:ℕ)∣2^8061+1 :=
    dvd_of_negative_power (by reduce_mod_char)
  have source_64489 := first_source (d := 8061) h hf hPeriod_64489
    (by norm_num : (64489:ℕ).Prime) (by decide)
    (by norm_num [Nat.ModEq]) hBase_64489
  have source_6449 := simple_successor h source_64489 (by decide) (by decide)
    (by norm_num : (6449:ℕ).Prime) (by decide) (by decide)
  exact simple_collision h source_64489 source_6449 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (5:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem exclude_166 {n t : ℕ} (h : Branch n t) (hThree : n.factorization 3 % 8=4) 
    (hDiv : 166∣t) : ¬(fermat t).Prime := by
  intro hf
  have source_41 := fixed_prime_41 h hThree
  have hPeriod_163673 : 166∣t := hDiv
  have hBase_163673 : (163673:ℕ)∣2^499+1 :=
    dvd_of_negative_power (by reduce_mod_char)
  have source_163673 := first_source (d := 499) h hf hPeriod_163673
    (by norm_num : (163673:ℕ).Prime) (by decide)
    (by norm_num [Nat.ModEq]) hBase_163673
  exact simple_collision h source_41 source_163673 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (7:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem exclude_178 {n t : ℕ} (h : Branch n t) (hThree : n.factorization 3 % 8=4) 
    (hDiv : 178∣t) : ¬(fermat t).Prime := by
  intro hf
  have source_41 := fixed_prime_41 h hThree
  have hPeriod_13963 : 178∣t := hDiv
  have hBase_13963 : (13963:ℕ)∣2^537+1 :=
    dvd_of_negative_power (by reduce_mod_char)
  have source_13963 := first_source (d := 537) h hf hPeriod_13963
    (by norm_num : (13963:ℕ).Prime) (by decide)
    (by norm_num [Nat.ModEq]) hBase_13963
  have source_3491 := simple_successor h source_13963 (by decide) (by decide)
    (by norm_num : (3491:ℕ).Prime) (by decide) (by decide)
  have source_97 := simple_successor h source_3491 (by decide) (by decide)
    (by norm_num : (97:ℕ).Prime) (by decide) (by decide)
  exact simple_collision h source_41 source_97 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (7:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

def internalPeriods : Finset ℕ := {86, 123, 131, 146, 158}

theorem exclude_internal {n t : ℕ} (h : Branch n t) 
    (hDiv : ∃ k ∈ internalPeriods, k∣t) : ¬(fermat t).Prime := by
  obtain ⟨k,hk,hkt⟩ := hDiv
  simp only [internalPeriods,mem_insert,mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact exclude_86 h hkt
  · exact exclude_123 h hkt
  · exact exclude_131 h hkt
  · exact exclude_146 h hkt
  · exact exclude_158 h hkt

#print axioms Erdos1052Fermat764.exclude_internal

def allPeriods : Finset ℕ := {34, 47, 74, 82, 86, 106, 111, 123, 131, 146, 158, 166, 178}

theorem exclude_all {n t : ℕ} (h : Branch n t) (hThree : n.factorization 3 % 8=4) 
    (hDiv : ∃ k ∈ allPeriods, k∣t) : ¬(fermat t).Prime := by
  obtain ⟨k,hk,hkt⟩ := hDiv
  simp only [allPeriods,mem_insert,mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_34 h hThree hkt
  · exact exclude_47 h hThree hkt
  · exact exclude_74 h hThree hkt
  · exact exclude_82 h hThree hkt
  · exact exclude_86 h hkt
  · exact exclude_106 h hThree hkt
  · exact exclude_111 h hThree hkt
  · exact exclude_123 h hkt
  · exact exclude_131 h hkt
  · exact exclude_146 h hkt
  · exact exclude_158 h hkt
  · exact exclude_166 h hThree hkt
  · exact exclude_178 h hThree hkt

#print axioms Erdos1052Fermat764.exclude_all

end Erdos1052Fermat764
