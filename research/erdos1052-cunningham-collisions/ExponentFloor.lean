import FiniteClasses1
import FiniteClasses2
import FiniteClasses3
import FiniteClasses4
import FiniteClasses5
import OtherClasses

/-! A finite lower bound for the registered odd-exponent branch. -/

namespace Erdos1052ExtraExponentClasses

open Finset

def smallExceptions : Finset ℕ :=
  {1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311,
  313, 347, 353, 383}

def registeredDivisors : Finset ℕ :=
  {419, 433, 449, 467, 569, 577, 617, 641, 769, 809, 881, 929,
  937, 977, 1009, 1041, 1049, 1097, 1153, 1193, 1249, 1289, 1329, 1345,
  1361}

def checkedDivisors : Finset ℕ :=
  {269, 271, 311, 313, 347, 353, 383, 409, 431, 443, 457, 521,
  547, 571, 593, 599, 601, 643, 653, 673, 691, 709, 719, 757,
  761, 811, 829, 857, 863, 939, 953, 983, 1033, 1051, 1059, 1063,
  1069, 1087, 1109, 1129, 1163, 1201, 1217, 1231, 1257, 1263, 1291, 1297,
  1299, 1301, 1303, 1317, 1321, 1371, 1373, 1383, 1401, 1409, 1423, 1429,
  1437, 1453, 1471, 1473, 1489}

set_option maxRecDepth 15000 in
theorem excludes_checked {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p)) :
    ∀ d ∈ checkedDivisors, a % (2*d) ≠ d := by
  intro d member
  simp only [checkedDivisors, mem_insert, mem_singleton] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Erdos1052Class409.avoids_269_and_353 hP balance).1
  · exact excludes_271 hP balance
  · exact excludes_311 hP balance
  · exact excludes_313 hP balance
  · exact excludes_347 hP balance
  · exact (Erdos1052Class409.avoids_269_and_353 hP balance).2
  · exact excludes_383 hP balance
  · exact Erdos1052Class409.collision409 hP balance
  · exact excludes_431 hP balance
  · exact excludes_443 hP balance
  · exact excludes_457 hP balance
  · exact excludes_521 hP balance
  · exact excludes_547 hP balance
  · exact excludes_571 hP balance
  · exact excludes_593 hP balance
  · exact excludes_599 hP balance
  · exact excludes_601 hP balance
  · exact excludes_643 hP balance
  · exact excludes_653 hP balance
  · exact excludes_673 hP balance
  · exact excludes_691 hP balance
  · exact excludes_709 hP balance
  · exact excludes_719 hP balance
  · exact excludes_757 hP balance
  · exact excludes_761 hP balance
  · exact excludes_811 hP balance
  · exact excludes_829 hP balance
  · exact excludes_857 hP balance
  · exact excludes_863 hP balance
  · exact excludes_939 hP balance
  · exact excludes_953 hP balance
  · exact excludes_983 hP balance
  · exact excludes_1033 hP balance
  · exact excludes_1051 hP balance
  · exact excludes_1059 hP balance
  · exact excludes_1063 hP balance
  · exact excludes_1069 hP balance
  · exact excludes_1087 hP balance
  · exact excludes_1109 hP balance
  · exact excludes_1129 hP balance
  · exact excludes_1163 hP balance
  · exact excludes_1201 hP balance
  · exact excludes_1217 hP balance
  · exact excludes_1231 hP balance
  · exact excludes_1257 hP balance
  · exact excludes_1263 hP balance
  · exact excludes_1291 hP balance
  · exact excludes_1297 hP balance
  · exact excludes_1299 hP balance
  · exact excludes_1301 hP balance
  · exact excludes_1303 hP balance
  · exact excludes_1317 hP balance
  · exact excludes_1321 hP balance
  · exact excludes_1371 hP balance
  · exact excludes_1373 hP balance
  · exact excludes_1383 hP balance
  · exact excludes_1401 hP balance
  · exact excludes_1409 hP balance
  · exact excludes_1423 hP balance
  · exact excludes_1429 hP balance
  · exact excludes_1437 hP balance
  · exact excludes_1453 hP balance
  · exact excludes_1471 hP balance
  · exact excludes_1473 hP balance
  · exact excludes_1489 hP balance

private def earlyWitnesses : List ℕ :=
  [53, 21, 281, 17, 27, 61, 313, 107, 47, 337, 15, 353,
  19, 41, 29, 35, 131, 401, 409, 139, 17, 433, 21, 449,
  457, 15, 43, 37, 163, 71, 101, 19, 521, 23, 179, 109,
  79, 17, 569, 577, 15, 593, 601, 21, 617, 25, 211, 641,
  59, 73, 19, 673, 227, 53, 17, 15, 23, 103, 27, 67,
  149, 251, 761, 769, 21, 157, 61, 89, 809, 19, 15, 17,
  29, 283, 857, 173, 97, 881, 127, 23, 181, 83, 307, 929,
  937, 15, 953, 31, 17, 977, 197, 331, 77, 1009, 113, 25,
  1033, 1041, 1049, 151, 15, 29, 23, 33, 1097, 17, 21, 19,
  1129, 379, 229, 1153, 27, 167, 107, 15, 1193, 1201, 31, 1217,
  25, 137, 17, 1249, 419, 23, 19, 21, 1289, 1297, 15, 101,
  1321, 1329, 191, 1345, 33, 1361, 37, 17, 277, 199, 467, 1409,
  109, 15]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem early_witness : ∀ i : Fin 146,
    let d := earlyWitnesses[i.val]?.getD 0
    (265+8*i.val) % (2*d)=d ∧
    ((1≤d ∧ d≤400 ∧ d∉smallExceptions) ∨ d=401 ∨
      d∈registeredDivisors ∨ d∈checkedDivisors) := by decide +kernel

/-- The existing centred-divisor guards and the new exclusions remove all eligible exponents below 1433. -/
theorem exponent_at_least_1433 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    (large : 262≤a) (modEight : a%8=1)
    (small : ∀ d, 1≤d → d≤400 → d∉smallExceptions → a%(2*d)≠d)
    (no401 : a%802≠401) (earlier : ∀ d∈registeredDivisors, a%(2*d)≠d) : 1433≤a := by
  by_contra! low
  let i : Fin 146 := ⟨(a-265)/8, by omega⟩
  have form : a = 265+8*i.val := by dsimp [i]; omega
  obtain ⟨hit, reason⟩ := early_witness i
  rw [← form] at hit
  rcases reason with ⟨lo,hi,absent⟩ | h401 | old | new
  · exact (small _ lo hi absent) hit
  · exact no401 (by simpa only [h401] using hit)
  · exact earlier _ old hit
  · exact excludes_checked hP balance _ new hit

end Erdos1052ExtraExponentClasses

#print axioms Erdos1052ExtraExponentClasses.excludes_checked
#print axioms Erdos1052ExtraExponentClasses.early_witness
#print axioms Erdos1052ExtraExponentClasses.exponent_at_least_1433
