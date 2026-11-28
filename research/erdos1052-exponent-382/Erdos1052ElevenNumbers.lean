import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar

namespace Erdos1052ElevenNumbers

private theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  apply h
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h'
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

private theorem prime_from_lucas_list {p : ℕ} (a : ZMod p) (fac : List (ℕ × ℕ))
    (hProduct : p - 1 = (fac.map (fun q => q.1 ^ q.2)).prod)
    (hPrime : ∀ q ∈ fac, q.1.Prime) (hOne : a ^ (p - 1) = 1)
    (hNotOne : ∀ q ∈ fac, a ^ ((p - 1) / q.1) ≠ 1) : p.Prime := by
  refine lucas_primality p a hOne ?_
  intro r hr hd
  rw [hProduct] at hd
  obtain ⟨v, hv, hDiv⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
  have hEq := (Nat.prime_dvd_prime_iff_eq hr (hPrime q hq)).mp (hr.dvd_of_dvd_pow hDiv)
  rw [hEq]
  exact hNotOne q hq

theorem prime_212601841 : Nat.Prime 212601841 := by
  apply prime_from_lucas_list (34 : ZMod 212601841) [(2, 4), (3, 1), (5, 1), (11, 2), (7321, 1)]
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rw [show (212601841 - 1 : ℕ) = 212601840 by decide]
    reduce_mod_char
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · change (34 : ZMod 212601841) ^ ((212601841 - 1) / 2) ≠ 1
      rw [show (212601841 - 1 : ℕ) / 2 = 106300920 by decide]
      have h : (34 : ZMod 212601841) ^ 106300920 = ((212601840 : ℕ) : ZMod 212601841) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (34 : ZMod 212601841) ^ ((212601841 - 1) / 3) ≠ 1
      rw [show (212601841 - 1 : ℕ) / 3 = 70867280 by decide]
      have h : (34 : ZMod 212601841) ^ 70867280 = ((112283286 : ℕ) : ZMod 212601841) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (34 : ZMod 212601841) ^ ((212601841 - 1) / 5) ≠ 1
      rw [show (212601841 - 1 : ℕ) / 5 = 42520368 by decide]
      have h : (34 : ZMod 212601841) ^ 42520368 = ((1757040 : ℕ) : ZMod 212601841) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (34 : ZMod 212601841) ^ ((212601841 - 1) / 11) ≠ 1
      rw [show (212601841 - 1 : ℕ) / 11 = 19327440 by decide]
      have h : (34 : ZMod 212601841) ^ 19327440 = ((11021153 : ℕ) : ZMod 212601841) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (34 : ZMod 212601841) ^ ((212601841 - 1) / 7321) ≠ 1
      rw [show (212601841 - 1 : ℕ) / 7321 = 29040 by decide]
      have h : (34 : ZMod 212601841) ^ 29040 = ((82352422 : ℕ) : ZMod 212601841) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)

theorem prime_9768997162071483134919121 : Nat.Prime 9768997162071483134919121 := by
  apply prime_from_lucas_list (47 : ZMod 9768997162071483134919121) [(2, 4), (3, 2), (5, 1), (7, 1), (11, 2), (13, 1), (19, 1), (37, 1), (1117, 1), (7321, 1), (10657, 1), (20113, 1)]
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rw [show (9768997162071483134919121 - 1 : ℕ) = 9768997162071483134919120 by decide]
    reduce_mod_char
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (47 : ZMod 9768997162071483134919121) ^ ((9768997162071483134919121 - 1) / 2) ≠ 1
      rw [show (9768997162071483134919121 - 1 : ℕ) / 2 = 4884498581035741567459560 by decide]
      have h : (47 : ZMod 9768997162071483134919121) ^ 4884498581035741567459560 = ((9768997162071483134919120 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (47 : ZMod 9768997162071483134919121) ^ ((9768997162071483134919121 - 1) / 3) ≠ 1
      rw [show (9768997162071483134919121 - 1 : ℕ) / 3 = 3256332387357161044973040 by decide]
      have h : (47 : ZMod 9768997162071483134919121) ^ 3256332387357161044973040 = ((7899993115211040913757008 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (47 : ZMod 9768997162071483134919121) ^ ((9768997162071483134919121 - 1) / 5) ≠ 1
      rw [show (9768997162071483134919121 - 1 : ℕ) / 5 = 1953799432414296626983824 by decide]
      have h : (47 : ZMod 9768997162071483134919121) ^ 1953799432414296626983824 = ((4288589357619617798532537 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (47 : ZMod 9768997162071483134919121) ^ ((9768997162071483134919121 - 1) / 7) ≠ 1
      rw [show (9768997162071483134919121 - 1 : ℕ) / 7 = 1395571023153069019274160 by decide]
      have h : (47 : ZMod 9768997162071483134919121) ^ 1395571023153069019274160 = ((5639828303218323577090712 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (47 : ZMod 9768997162071483134919121) ^ ((9768997162071483134919121 - 1) / 11) ≠ 1
      rw [show (9768997162071483134919121 - 1 : ℕ) / 11 = 888090651097407557719920 by decide]
      have h : (47 : ZMod 9768997162071483134919121) ^ 888090651097407557719920 = ((5667525756806391231117949 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (47 : ZMod 9768997162071483134919121) ^ ((9768997162071483134919121 - 1) / 13) ≠ 1
      rw [show (9768997162071483134919121 - 1 : ℕ) / 13 = 751461320159344856532240 by decide]
      have h : (47 : ZMod 9768997162071483134919121) ^ 751461320159344856532240 = ((9768997162071483134919000 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (47 : ZMod 9768997162071483134919121) ^ ((9768997162071483134919121 - 1) / 19) ≠ 1
      rw [show (9768997162071483134919121 - 1 : ℕ) / 19 = 514157745372183322890480 by decide]
      have h : (47 : ZMod 9768997162071483134919121) ^ 514157745372183322890480 = ((8391621420337878860801996 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (47 : ZMod 9768997162071483134919121) ^ ((9768997162071483134919121 - 1) / 37) ≠ 1
      rw [show (9768997162071483134919121 - 1 : ℕ) / 37 = 264026950326256300943760 by decide]
      have h : (47 : ZMod 9768997162071483134919121) ^ 264026950326256300943760 = ((6648229900347126192264501 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (47 : ZMod 9768997162071483134919121) ^ ((9768997162071483134919121 - 1) / 1117) ≠ 1
      rw [show (9768997162071483134919121 - 1 : ℕ) / 1117 = 8745744997378230201360 by decide]
      have h : (47 : ZMod 9768997162071483134919121) ^ 8745744997378230201360 = ((3920510348259009007446105 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (47 : ZMod 9768997162071483134919121) ^ ((9768997162071483134919121 - 1) / 7321) ≠ 1
      rw [show (9768997162071483134919121 - 1 : ℕ) / 7321 = 1334380161463117488720 by decide]
      have h : (47 : ZMod 9768997162071483134919121) ^ 1334380161463117488720 = ((4597432791321002881498076 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (47 : ZMod 9768997162071483134919121) ^ ((9768997162071483134919121 - 1) / 10657) ≠ 1
      rw [show (9768997162071483134919121 - 1 : ℕ) / 10657 = 916674219956036702160 by decide]
      have h : (47 : ZMod 9768997162071483134919121) ^ 916674219956036702160 = ((956146248113630261545971 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (47 : ZMod 9768997162071483134919121) ^ ((9768997162071483134919121 - 1) / 20113) ≠ 1
      rw [show (9768997162071483134919121 - 1 : ℕ) / 20113 = 485705621342986284240 by decide]
      have h : (47 : ZMod 9768997162071483134919121) ^ 485705621342986284240 = ((5059379444110412523008726 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)

theorem prime_1990415149 : Nat.Prime 1990415149 := by
  apply prime_from_lucas_list (2 : ZMod 1990415149) [(2, 2), (3, 1), (17, 1), (19, 1), (37, 1), (13879, 1)]
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rw [show (1990415149 - 1 : ℕ) = 1990415148 by decide]
    reduce_mod_char
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 1990415149) ^ ((1990415149 - 1) / 2) ≠ 1
      rw [show (1990415149 - 1 : ℕ) / 2 = 995207574 by decide]
      have h : (2 : ZMod 1990415149) ^ 995207574 = ((1990415148 : ℕ) : ZMod 1990415149) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (2 : ZMod 1990415149) ^ ((1990415149 - 1) / 3) ≠ 1
      rw [show (1990415149 - 1 : ℕ) / 3 = 663471716 by decide]
      have h : (2 : ZMod 1990415149) ^ 663471716 = ((1808661697 : ℕ) : ZMod 1990415149) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (2 : ZMod 1990415149) ^ ((1990415149 - 1) / 17) ≠ 1
      rw [show (1990415149 - 1 : ℕ) / 17 = 117083244 by decide]
      have h : (2 : ZMod 1990415149) ^ 117083244 = ((1355872713 : ℕ) : ZMod 1990415149) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (2 : ZMod 1990415149) ^ ((1990415149 - 1) / 19) ≠ 1
      rw [show (1990415149 - 1 : ℕ) / 19 = 104758692 by decide]
      have h : (2 : ZMod 1990415149) ^ 104758692 = ((1294032849 : ℕ) : ZMod 1990415149) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (2 : ZMod 1990415149) ^ ((1990415149 - 1) / 37) ≠ 1
      rw [show (1990415149 - 1 : ℕ) / 37 = 53795004 by decide]
      have h : (2 : ZMod 1990415149) ^ 53795004 = ((644719483 : ℕ) : ZMod 1990415149) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)
    · change (2 : ZMod 1990415149) ^ ((1990415149 - 1) / 13879) ≠ 1
      rw [show (1990415149 - 1 : ℕ) / 13879 = 143412 by decide]
      have h : (2 : ZMod 1990415149) ^ 143412 = ((1794969346 : ℕ) : ZMod 1990415149) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by decide)

def factorAt97 : ℕ := 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361


/-- Candidate divisors obtained from the public factorizations, checked below
by direct divisibility and congruence. No primality certificate is needed. -/
def residueWitnesses : List (ℕ × ℕ) :=
  [(7, 29), (17, 137), (29, 32637413),
    (31, 4311672901046383796549), (37, 149), (41, 2789),
    (43, 173), (47, 6678701), (53, 410982353),
    (59, 1291321673), (67, 47271776033), (71, 6896695512898403271082223952161993974407591311981),
    (73, 293), (79, 2325820989287069), (83, 4331273),
    (103, 1820248831453728903079155734889112351429153639197869), (109, 90833189), (151, 611699189),
    (107, 167682147711592821398735713993001367086093),
    (157, 60917),
    (167, 14235995907758631892531697715944750931872259404844380963512850552189),
    (173, 3461),
    (179, 1433),
    (181, 2897)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem residue_certificate : ∀ row ∈ residueWitnesses,
    row.2 % 3 = 2 ∧ ¬ 2 ∣ row.2 ∧ ¬ 5 ∣ row.2 ∧ ¬ 11 ∣ row.2 ∧
      row.2 ∣ 1 + 11 ^ (2 * row.1) := by
  decide


set_option maxRecDepth 4096 in
theorem prime_below_191_cases : ∀ q : Fin 191, q.val.Prime → q.val ≠ 2 →
    q.val ∈ ({3, 5, 11, 13, 19, 23, 61, 89, 113, 127, 131, 137, 139, 149, 163, 97, 101} : Finset ℕ) ∨
      ∃ row ∈ residueWitnesses, q.val = row.1 := by
  decide


#print axioms residue_certificate
#print axioms prime_below_191_cases

end Erdos1052ElevenNumbers
