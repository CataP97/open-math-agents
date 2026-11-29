"""Render the certified contiguous blocks as Lean data."""
from pathlib import Path
import json
from build_primes import blocks

ROOT = Path(__file__).resolve().parent


def main():
    scan = json.loads((ROOT / "scan-radius1024.json").read_text())
    intervals = scan["intervals"]
    start, end = scan["center"] - scan["radius"], scan["center"] + scan["radius"]
    assert scan["width"] == 19 and not scan["possible"] and not scan["singles"]
    assert [n for r in intervals for n in range(r["begin"], r["begin"] + r["length"])] == list(range(start, end + 1))
    fields = ("begin", "length", "factor", "p", "cutoff")
    data = blocks(["⟨" + ", ".join(str(r[k]) for k in fields) + "⟩" for r in intervals], 2)
    lean = f"""import CertifiedPrimes
import IntervalObstruction
import Mathlib.Tactic

/-! A checked exclusion of every 19-term endpoint within 1024 of the witness. -/

namespace Erdos396WindowSearch

open Erdos396Interval
open Erdos396Witness (carryCount)
open Erdos396Eighteen (checkedPrimes prime_from_list)
open Finset

set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

structure Window where
  start : ℕ
  length : ℕ
  factor : ℕ
  prime : ℕ
  cutoff : ℕ

def Window.endpoints (row : Window) : List ℕ :=
  (List.range row.length).map (fun i => row.start + i)

def Window.check (row : Window) : Bool :=
  checkedPrimes.contains row.prime &&
    decide (0 < row.factor ∧ row.prime ∣ row.factor ∧ 18 < row.prime ∧ row.factor ≤ row.start ∧
      row.start + row.length ≤ row.factor + 19 ∧
      (row.factor + 18) + (row.factor + 18) < row.prime ^ row.cutoff ∧
      carryCount row.prime (row.factor + 18) row.cutoff = 0)


def windows : List Window :=
  [{data}]

private theorem all_checked : windows.all Window.check = true := by decide +kernel

theorem window_checked {{row : Window}} (h : row ∈ windows) {{n : ℕ}}
    (hn : n ∈ row.endpoints) : ¬ n.descFactorial 19 ∣ n.centralBinom := by
  have valid := List.all_eq_true.mp all_checked row h
  have split := (Bool.and_eq_true _ _).mp valid
  have prime : row.prime.Prime := prime_from_list
    (by simpa only [List.contains_eq_mem, decide_eq_true_eq] using split.1)
  obtain ⟨positive, divides, short, start, length, upper, none⟩ := of_decide_eq_true split.2
  obtain ⟨i, hi, eq⟩ := List.mem_map.mp hn
  have ilt := List.mem_range.mp hi
  have low : row.factor ≤ n := by omega
  have high : n ≤ row.factor + 18 := by omega
  have power : row.prime^1 ∣ row.factor := by simpa using divides
  have deficit : carryCount row.prime (row.factor + 18) row.cutoff < 1 := by simp [none]
  exact right_endpoint_excludes positive prime power short upper deficit low high


private theorem coverage : windows.flatMap Window.endpoints =
    (List.range {end - start + 1}).map (fun i => {start} + i) := by decide +kernel

/-- All 2,049 endpoints in this interval fail the 19-factor divisibility condition. -/
theorem neighborhood_fails {{n : ℕ}} (low : {start} ≤ n) (high : n ≤ {end}) :
    ¬ n.descFactorial 19 ∣ n.centralBinom := by
  have member : n ∈ windows.flatMap Window.endpoints := by
    rw [coverage]
    exact List.mem_map.mpr ⟨n - {start}, List.mem_range.mpr (by omega), by omega⟩
  obtain ⟨row, hr, hn⟩ := List.mem_flatMap.mp member
  exact window_checked hr hn

end Erdos396WindowSearch

#print axioms Erdos396WindowSearch.window_checked
#print axioms Erdos396WindowSearch.neighborhood_fails
"""
    (ROOT / "CertifiedWindows.lean").write_text(lean)


if __name__ == "__main__":
    main()
