import SquareRow

/-! A fixed pair of residue classes gives both square rows when the prime
ratio is close to four thirds. -/

namespace Erdos396SquareRows

private theorem scaled_remainder_carry {M b z Q d : ℕ} (hM : 0 < M)
    (eq : M * z = b * Q + d)
    (half : M ≤ 2 * (Q % M))
    (small : b * (Q % M) + d < M * b) :
    b ≤ 2 * (z % b) := by
  have expand : b * Q + d = b * (Q % M) + d + (M * b) * (Q / M) := by
    calc
      b * Q + d = b * (Q % M + M * (Q / M)) + d := by rw [Nat.mod_add_div]
      _ = _ := by ring
  have hh := congrArg (fun n : ℕ => n % (M * b)) eq
  rw [Nat.mul_mod_mul_left, expand, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small] at hh
  have result : M * b ≤ M * (2 * (z % b)) := by
    rw [← mul_assoc, mul_comm M 2, mul_assoc, hh]
    have h := Nat.mul_le_mul_right b half
    nlinarith only [h]
  exact (Nat.mul_le_mul_left_iff hM).mp result

private theorem carry_in_band {M x j : ℕ}
    (left : (2 * j + 1) * M ≤ 2 * x) (right : x < (j + 1) * M) :
    M ≤ 2 * (x % M) := by
  have lo : j * M ≤ x := by nlinarith only [left]
  have hi : x - j * M < M := by
    rw [Nat.add_mul, Nat.one_mul] at right
    omega
  have decomp : x = x - j * M + M * j := by rw [mul_comm M j, Nat.sub_add_cancel lo]
  have rem : x % M = x - j * M := by
    conv => lhs; rw [decomp]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  rw [rem]
  have sum : x - j * M + j * M = x := Nat.sub_add_cancel lo
  nlinarith only [left, sum]

/-- Both candidate square rows are paid for by the same pair of primes.
The two binomial coefficients have their respective shifted endpoints. -/
theorem common_square_rows {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (large : 100 < p) (pc : p % 720 = 113) (qc : q % 720 = 151)
    (lower : 4 * p ≤ 3 * q) (upper : 50 * q ≤ 67 * p)
    (close : 10 * (3 * q - 4 * p) ^ 2 ≤ p) :
    (p * q) ^ 2 ∣ ((p * q) ^ 2 + 5).centralBinom ∧
      5 * (p * q) ^ 2 ∣ (5 * (p * q) ^ 2 + 1).centralBinom := by
  let A := 24 * q - 16 * p
  let B := 24 * p - 9 * q
  let d := 3 * q - 4 * p
  have hpq : p < q := by omega
  have ha : 16 * p ≤ 24 * q := by omega
  have hb : 9 * q ≤ 24 * p := by omega
  have keyA : 9 * q ^ 2 = p * A + d ^ 2 := by
    dsimp [A, d]
    zify [ha, lower]
    ring
  have keyB : 16 * p ^ 2 = q * B + d ^ 2 := by
    dsimp [B, d]
    zify [hb, lower]
    ring
  have pd := Nat.div_add_mod p 720
  have qd := Nat.div_add_mod q 720
  rw [pc] at pd
  rw [qc] at qd
  have modA : A % 9 = 7 := by dsimp [A]; omega
  have modB : B % 16 = 9 := by dsimp [B]; omega
  have mod5A : (5 * A) % 9 = 8 := by omega
  have mod5B : (5 * B) % 16 = 13 := by omega
  have sqsmall : 10 * d ^ 2 ≤ p := close
  have firstP : p ≤ 2 * (q ^ 2 % p) :=
    scaled_remainder_carry (by decide) keyA (by rw [modA]; decide) (by rw [modA]; omega)
  have firstQ : q ≤ 2 * (p ^ 2 % q) :=
    scaled_remainder_carry (by decide) keyB (by rw [modB]; decide) (by rw [modB]; omega)
  have key5A : 9 * (5 * q ^ 2) = p * (5 * A) + 5 * d ^ 2 := by
    nlinarith only [keyA]
  have key5B : 16 * (5 * p ^ 2) = q * (5 * B) + 5 * d ^ 2 := by
    nlinarith only [keyB]
  have first5P : p ≤ 2 * ((5 * q ^ 2) % p) :=
    scaled_remainder_carry (by decide) key5A (by rw [mod5A]; decide) (by rw [mod5A]; omega)
  have first5Q : q ≤ 2 * ((5 * p ^ 2) % q) :=
    scaled_remainder_carry (by decide) key5B (by rw [mod5B]; decide) (by rw [mod5B]; omega)
  have low := Nat.pow_le_pow_left lower 2
  have high := Nat.pow_le_pow_left upper 2
  norm_num [mul_pow] at low high
  have pSquarePositive : 0 < p ^ 2 := pow_pos hp.pos 2
  have highP : p ^ 2 ≤ 2 * (q ^ 2 % p ^ 2) :=
    carry_in_band (j := 1) (by omega) (by omega)
  have highQ : q ^ 2 ≤ 2 * (p ^ 2 % q ^ 2) :=
    carry_in_band (j := 0) (by omega) (by omega)
  have high5P : p ^ 2 ≤ 2 * ((5 * q ^ 2) % p ^ 2) :=
    carry_in_band (j := 8) (by omega) (by omega)
  have high5Q : q ^ 2 ≤ 2 * ((5 * p ^ 2) % q ^ 2) :=
    carry_in_band (j := 2) (by omega) (by omega)
  have c1 : squareCarryTest 1 p q := by
    simpa [squareCarryTest] using And.intro firstP ⟨highP, firstQ, highQ⟩
  have c5 : squareCarryTest 5 p q := ⟨first5P, high5P, first5Q, high5Q⟩
  refine ⟨?_, ?_⟩
  · simpa only [one_mul] using (square_row_iff (c := 1) (i := 5) hp hq hpq (by omega) (by omega)).mpr c1
  · let n := 5 * (p * q) ^ 2 + 1
    change 5 * (p * q) ^ 2 ∣ n.centralBinom
    have pair_dvd : (p * q) ^ 2 ∣ n.centralBinom :=
      (square_row_iff (c := 5) (i := 1) hp hq hpq (by omega) (by omega)).mpr c5
    have pp : p ≡ 3 [MOD 5] := by change p % 5 = 3; omega
    have qq : q ≡ 1 [MOD 5] := by change q % 5 = 1; omega
    have rem5 : (p * q) ^ 2 % 5 = 4 :=
      ((pp.mul qq).pow 2).trans (by decide : (3 * 1 : ℕ) ^ 2 ≡ 4 [MOD 5])
    have rem25 : n % 25 = 21 := by
      change (5 * (p * q) ^ 2 + 1) % (5 * 5) = 21
      rw [mul_add_remainder (by decide) (by decide), rem5]
    have d5 : 5 ∣ n.centralBinom :=
      one_carry_at (j := 2) (by norm_num) (by decide) (by change 25 ≤ n % 25 + n % 25; rw [rem25]; decide)
    have prime5 : Nat.Prime 5 := by norm_num
    have cp := (Nat.coprime_primes prime5 hp).mpr (by omega)
    have cq := (Nat.coprime_primes prime5 hq).mpr (by omega)
    exact ((cp.mul_right cq).pow_right 2).mul_dvd_of_dvd_of_dvd d5 pair_dvd

theorem explicit_common_pair :
    (113 * 151) ^ 2 ∣ ((113 * 151) ^ 2 + 5).centralBinom ∧
      5 * (113 * 151) ^ 2 ∣ (5 * (113 * 151) ^ 2 + 1).centralBinom :=
  common_square_rows (p := 113) (q := 151) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

#print axioms common_square_rows
#print axioms explicit_common_pair

end Erdos396SquareRows
