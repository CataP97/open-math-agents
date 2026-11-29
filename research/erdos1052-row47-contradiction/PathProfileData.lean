import PathPotential

namespace Erdos1052Row47Paths

open Finset

def paidCandidates : Finset ℕ := {53,71,107,191,281,383,431,563}

def smallCandidates : Finset ℕ := insert 127 paidCandidates

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem small_terminal_table : ∀ r : Fin 601, 53 ≤ r.val → r.val.Prime →
    r.val ∉ ({7,17,23,31,47,67,83,331,661}:Finset ℕ) → ordCompl[2] (r.val+1) ∣ 34263 →
    r.val ∈ smallCandidates := by decide +kernel

def ternary (L : Finset ℕ) : ℕ := ∑ r∈L,(r+1).factorization 3

def other (L : Finset ℕ) : ℕ := ∑ r∈L,(r+1).factorization 47

/-- Upper bounds for the depth-three potentials in millionths. -/
def scaled (budget r : ℕ) : ℕ :=
  (match r with
   | 53  => [25656,26002,26002,26002,26002]
   | 71  => [17486,18196,18196,18196,18196]
   | 107 => [9459,11012,11012,11012,11012]
   | 127 => [7981,9180,9235,9235,9235]
   | 191 => [5320,5454,5454,5454,5454]
   | 281 => [4510,4659,4659,4659,4659]
   | 383 => [3911,3911,3911,3911,3911]
   | 431 => [2960,3004,3004,3004,3004]
   | 563 => [2292,2292,2292,2292,2292]
   | _   => []).getD budget 0


def threshold : ℚ := 1-((2:ℚ)^15/34263)*(1+1/(2:ℚ)^40)

def paidSlack (L : Finset ℕ) : ℕ := 4-ternary L + (1-other L)

end Erdos1052Row47Paths

#print axioms Erdos1052Row47Paths.small_terminal_table
