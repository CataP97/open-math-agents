import LargeRowObstruction
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Factorial.Basic

/-! A gcd with a fixed factorial checks the large-prime witness in each row. -/
namespace Erdos396SeventhShell

open Erdos396FirstShell

theorem prime_of_factorial_gcd {p B : ℕ} (two : 2≤p) (small : p<(B+1)^2)
    (gcd : Nat.gcd p (Nat.factorial B)=1) : p.Prime := by
  by_contra composite
  have sq := Nat.minFac_sq_le_self (by omega : 0<p) composite
  have prime := Nat.minFac_prime (by omega : p≠1)
  have bound : p.minFac≤B := by
    by_contra! large
    have le := Nat.pow_le_pow_left (by omega : B+1≤p.minFac) 2
    exact (not_le_of_gt small) (le.trans sq)
  have common := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial prime.pos bound)
  rw [gcd] at common
  exact prime.not_dvd_one common

private def trialFactorial : ℕ :=
  0x20a97f3a0efa07836e680bf53743329d01ae0e584d8c8912863900d4b2cd4ea0fd23892192c28277696d23cf8f7f253c0d61d3387d07daf89781f27dd23908f26025cb9dbd77fda94973cdd354d8e53df363c3d49f8a7a31595152aaf37eadff2e2fac3f037bff93350238c0329e4c4c50248d70084fd12048ed2252a222c2c478663cd18dbf063ec7267a0e4a1b950b4a79d9cdc698d523471e1d20b923fe0c856fc3271abe89d2f82a5bcf3ab8d5c4055eaa73ccf880236ff7338046a1159150bbd2c560ab6c43e728c256d341e799ddac968546bcb157238865581c9bb270d9e4fe839b32b4e0a1a91997cae345f0433ceeaf2bdb45333c055bd87401e04d185a78df89f7df4d8dd52d567aad4a0a8ac697e66c3d7a5ec2c5af82ec813128efbdfff07503c4b9d66bd0caab5e46a232fd0a45dd8aa1362a191e4514fbadcfa217ed494d869f6321f9afec02f4891087691d6e6552604cc228020228edc890798940dc933c76873bcf602a22bca3d72152c4afaf6b2e9b22caa67b63d96b86c4a92b2cd9dd0b9c37a33733753b1acbe0498d560407e8278a175c75a5174b44021b27dde6dd282365dd8168b6c0c775ae70b58054bd455d1053d373cbb18c03fb78bf9aa8b407e18b36b398a898a5a5ab9cdb9018b2c06b39cb8e3e52a257d198b20b1b1f7fce8f26e8750517ac2517620c9cf7019a44dde72221e5b75ecba7cdd5fed5ab9f877881dbd2b6a4961874b56762997d7d99e84f7d51cc2abfeb69bf43adff45956706e854c18b812e8caad1c240a92ecc47618dbc5de5b00ee02b9b60ebfc53fa39b5b6cee91b65bf2cbaab67ac0b43904a639f6c29d56f8eef5a71d16ad1c55c6fabd91ebe86033b7d8d7e16f0d3e1577efa2444d22e542eae23059b85c34f8914a4fc17b9293f07ae3041053bf87c4ae31bc4cb1cd96281d438aef7ca9b3fd1681d44ca17f3c7fe1948ddebdfbd1d9cf5b4f366e5314440b92b680577001e863dfe970980966fa4107bba228c5d2a06fd8fd074203718e1342122c9959235a89ac0f3537f122dab5ec85b309438b27cb9a559137af3613c58ea82aec10d8d6c4e8a8c38fcc269b6d92d59588dd2e5ed119bc83b32aff61fbf77bdfb943e249a802d6601d8cda938357a303c880c9b8f67097480b56e0c3373b42494cde0bc1247191ddc6a0af15ef3a8d202813318c251701ebd6547c509e391334406034ba2d085219be2391938da2963b88c2f0784fd20ae88402ac6b1ea0ae3ee45d745ca3a955e2ca2be4c2e9929ccf5e54c525a47e429ff1bcf8f523ef2ed3c3f82af7f6c0b6417b4c86e9a368c6963b0b3f545c13fe351dbe521b9002a4990d2d5df23469c169a3b0e81f917ce481e8ab88d2713e9759c797c61db47339f51a2878fdc6458323e2125e45a1981b83424c2de77bb2b70e59227c603385f557b63851d088ae1fabf4abef91408eed4e6f254d285ae972bedea6516edef0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem trial_factorial_eq : trialFactorial=Nat.factorial 1100 := by
  decide +kernel

def rowTest (w : ℕ) (row : ℕ×ℕ) : Bool :=
  let (n,p) := row
  decide (2≤p ∧ p<1101^2 ∧ Nat.gcd p trialFactorial=1 ∧
    2*n<p^2 ∧ n%p<w ∧ 2*(n%p)<p)

private theorem row_test_sound {w n p : ℕ} (valid : rowTest w (n,p)=true) :
    ¬n.descFactorial w∣n.centralBinom := by
  unfold rowTest at valid
  obtain ⟨two,small,gcd,big,inside,carry⟩ := of_decide_eq_true valid
  rw [trial_factorial_eq] at gcd
  have prime := prime_of_factorial_gcd two small gcd
  exact large_prime_window_obstruction prime big inside carry

theorem tested_rows_excluded {w : ℕ} {rows : List (ℕ×ℕ)}
    (checked : rows.all (rowTest w)=true) {n : ℕ} (member : n∈rows.map Prod.fst) :
    ¬n.descFactorial w∣n.centralBinom := by
  obtain ⟨⟨endpoint,p⟩,inList,found⟩ := List.mem_map.mp member
  change endpoint=n at found
  subst n
  exact row_test_sound (List.all_eq_true.mp checked _ inList)

end Erdos396SeventhShell

#print axioms Erdos396SeventhShell.prime_of_factorial_gcd
#print axioms Erdos396SeventhShell.tested_rows_excluded
