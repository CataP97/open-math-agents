import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-! Finite arithmetic certificate for the repeated-prime bound in the
thin multiplicity-one branch. -/

namespace Erdos1052KernelBound

structure PrefixState where
  heads : List ℕ
  nextMin : ℕ
  numerator : ℕ
  denominator : ℕ
deriving Repr

def initial : PrefixState := ⟨[3], 4, 4, 3⟩

def scale : ℕ := 1000000000000

def gapNumerator (s : PrefixState) : ℕ :=
  (2 * s.denominator - s.numerator) * scale - 12 * s.denominator

def cutoff (s : PrefixState) : ℕ :=
  1 + (4 * s.heads.length + 16) * s.denominator * scale / gapNumerator s

def choices : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: rest =>
    let next := choices rest
    next ++ next.map (fun selected => a :: selected)

def smallFactors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
def fermatBases : List ℕ := [2,3,5,7,11]

def modExp (a M : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % M
  | fuel + 1, exponent =>
    if exponent = 0 then 1 % M
    else
      let h := modExp a M fuel (exponent / 2)
      (h * h * (if exponent % 2 = 0 then 1 else a)) % M

def possiblePrime (p : ℕ) : Bool :=
  smallFactors.all (fun d => decide (p ≤ d ∨ p % d ≠ 0)) &&
  fermatBases.all (fun a => decide (p ≤ a ∨ modExp a p 40 (p-1) = 1))

def extend (s : PrefixState) (picked : List ℕ) (p : ℕ) : PrefixState :=
  ⟨(s.heads.filter (fun q => !picked.contains q)) ++ [p], p+1,
     s.numerator * (p+1), s.denominator * p⟩

def candidatesFor (s : PrefixState) (picked : List ℕ) (U : ℕ) :
    ℕ → ℕ → List PrefixState
  | 0, _ => []
  | fuel + 1, p =>
    if U < p then []
    else
      let rest := candidatesFor s picked U fuel (2 * p + 1)
      if decide (s.nextMin ≤ p) && possiblePrime p then extend s picked p :: rest
      else rest

def children (s : PrefixState) : List PrefixState :=
  (choices s.heads).flatMap fun picked =>
    candidatesFor s picked (cutoff s) 39 (2 * picked.prod - 1)

def closedSearch : ℕ → PrefixState → Bool
  | 0, _ => false
  | depth + 1, s =>
    if 2 * s.denominator < s.numerator then true
    else if gapNumerator s = 0 ∨ scale ≤ cutoff s then false
    else (children s).all (closedSearch depth)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem initial_certificate : closedSearch 25 initial = true := by decide +kernel

#print axioms initial_certificate

end Erdos1052KernelBound
