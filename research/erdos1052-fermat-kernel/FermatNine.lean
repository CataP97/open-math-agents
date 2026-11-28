import FermatPrimes
import FermatCrossSupply

/-! Residue certificates for the three prime factors of the ninth Fermat number. -/

namespace Erdos1052FermatNine

open Finset Erdos1052FermatPrimes Erdos1052FermatCrossSupply
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def primes : Finset ℕ := {2424833, 7455602825647884208337395736200454918783366342657, 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737}

theorem info {p : ℕ} (hp : p ∈ primes) :
    p.Prime ∧ 4 ≤ p ∧ p % 3 = 2 ∧ p ∣ 2^512+1 ∧ ¬p^2 ∣ 2^512+1 ∧ (512 : ℕ).Coprime p := by
  simp only [primes,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨prime_2424833,by decide +kernel,by decide +kernel,
      by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨prime_7455602825647884208337395736200454918783366342657,by decide +kernel,by decide +kernel,
      by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨prime_741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737,by decide +kernel,by decide +kernel,
      by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem cross_0_1 :
    ((7455602825647884208337395736200454918783366342657 : ℕ)^(2424833-1)-1).factorization 2424833 ≤ 1 := by
  apply base_valuation_le_one prime_2424833 (by decide +kernel)
  rw [Erdos1052Pocklington.pow_eq_of_modularPow (bits := 23)
    (residue := 1547062852665) (by decide +kernel) (by decide +kernel)]
  decide +kernel

private theorem cross_0_2 :
    ((741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 : ℕ)^(2424833-1)-1).factorization 2424833 ≤ 1 := by
  apply base_valuation_le_one prime_2424833 (by decide +kernel)
  rw [Erdos1052Pocklington.pow_eq_of_modularPow (bits := 23)
    (residue := 4141200117558) (by decide +kernel) (by decide +kernel)]
  decide +kernel

private theorem cross_1_0 :
    ((2424833 : ℕ)^(7455602825647884208337395736200454918783366342657-1)-1).factorization 7455602825647884208337395736200454918783366342657 ≤ 1 := by
  apply base_valuation_le_one prime_7455602825647884208337395736200454918783366342657 (by decide +kernel)
  rw [Erdos1052Pocklington.pow_eq_of_modularPow (bits := 164)
    (residue := 1529758291490568405513299687634479083135981919851411856179999498649731906393774722612290687204073) (by decide +kernel) (by decide +kernel)]
  decide +kernel

private theorem cross_1_2 :
    ((741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 : ℕ)^(7455602825647884208337395736200454918783366342657-1)-1).factorization 7455602825647884208337395736200454918783366342657 ≤ 1 := by
  apply base_valuation_le_one prime_7455602825647884208337395736200454918783366342657 (by decide +kernel)
  rw [Erdos1052Pocklington.pow_eq_of_modularPow (bits := 164)
    (residue := 13237586254092108962647799713324606515347332517410432310787705621052758284315452875164116751994716) (by decide +kernel) (by decide +kernel)]
  decide +kernel

private theorem cross_2_0 :
    ((2424833 : ℕ)^(741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737-1)-1).factorization 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ≤ 1 := by
  apply base_valuation_le_one prime_741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 (by decide +kernel)
  rw [Erdos1052Pocklington.pow_eq_of_modularPow (bits := 330)
    (residue := 184344111536504917760616381300400344623413183489500680866115982101193792089796285727024500729633166219426013703510633746230912460970744488649873362568069345797230701695246264970854364060152584260516) (by decide +kernel) (by decide +kernel)]
  decide +kernel

private theorem cross_2_1 :
    ((7455602825647884208337395736200454918783366342657 : ℕ)^(741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737-1)-1).factorization 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ≤ 1 := by
  apply base_valuation_le_one prime_741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 (by decide +kernel)
  rw [Erdos1052Pocklington.pow_eq_of_modularPow (bits := 330)
    (residue := 216821219166243777925761781350787875163678502258152929021599496073501776886485080002485526685295408689176715662303537441728152826833796312378584727471415388085444249551940432243671378018142047017433) (by decide +kernel) (by decide +kernel)]
  decide +kernel

theorem cross {p q : ℕ} (hp : p ∈ primes) (hq : q ∈ primes) (hne : q ≠ p) :
    (q^(p-1)-1).factorization p ≤ 1 := by
  simp only [primes,mem_insert,mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact (hne rfl).elim
  · exact cross_0_1
  · exact cross_0_2
  · exact cross_1_0
  · exact (hne rfl).elim
  · exact cross_1_2
  · exact cross_2_0
  · exact cross_2_1
  · exact (hne rfl).elim

#print axioms info
#print axioms cross

end Erdos1052FermatNine
