import SeedPaths

/-! Exact witnesses for the descending paths of @ubuwaits. -/

namespace Erdos1052FermatProgression

open Finset

set_option maxRecDepth 8192 in
private theorem prime_274177 : Nat.Prime 274177 := by
  let F : Finset (ℕ×ℕ) := {(2,8), (3,2), (7,1), (17,1)}
  apply prime_from_lucas (g := 5) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 3)
    · exact (by decide +kernel : Nat.Prime 7)
    · exact (by decide +kernel : Nat.Prime 17)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_137089 : Nat.Prime 137089 := by
  let F : Finset (ℕ×ℕ) := {(2,7), (3,2), (7,1), (17,1)}
  apply prime_from_lucas (g := 11) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 3)
    · exact (by decide +kernel : Nat.Prime 7)
    · exact (by decide +kernel : Nat.Prime 17)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_12497 : Nat.Prime 12497 := by
  let F : Finset (ℕ×ℕ) := {(2,4), (11,1), (71,1)}
  apply prime_from_lucas (g := 3) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 11)
    · exact (by decide +kernel : Nat.Prime 71)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_6939437 : Nat.Prime 6939437 := by
  let F : Finset (ℕ×ℕ) := {(2,2), (7,1), (139,1), (1783,1)}
  apply prime_from_lucas (g := 2) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 7)
    · exact (by decide +kernel : Nat.Prime 139)
    · exact (by decide +kernel : Nat.Prime 1783)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_55515497 : Nat.Prime 55515497 := by
  let F : Finset (ℕ×ℕ) := {(2,3), (6939437,1)}
  apply prime_from_lucas (g := 3) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact prime_6939437
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_733803839347 : Nat.Prime 733803839347 := by
  let F : Finset (ℕ×ℕ) := {(2,1), (3,1), (2203,1), (55515497,1)}
  apply prime_from_lucas (g := 2) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 3)
    · exact (by decide +kernel : Nat.Prime 2203)
    · exact prime_55515497
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  let F : Finset (ℕ×ℕ) := {(2,9), (3,5), (5,1), (12497,1), (733803839347,1)}
  apply prime_from_lucas (g := 21) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 3)
    · exact (by decide +kernel : Nat.Prime 5)
    · exact prime_12497
    · exact prime_733803839347
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_6761 : Nat.Prime 6761 := by
  let F : Finset (ℕ×ℕ) := {(2,3), (5,1), (13,2)}
  apply prime_from_lucas (g := 3) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 5)
    · exact (by decide +kernel : Nat.Prime 13)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_933019 : Nat.Prime 933019 := by
  let F : Finset (ℕ×ℕ) := {(2,1), (3,1), (23,1), (6761,1)}
  apply prime_from_lucas (g := 3) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 3)
    · exact (by decide +kernel : Nat.Prime 23)
    · exact prime_6761
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_39929 : Nat.Prime 39929 := by
  let F : Finset (ℕ×ℕ) := {(2,3), (7,1), (23,1), (31,1)}
  apply prime_from_lucas (g := 3) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 7)
    · exact (by decide +kernel : Nat.Prime 23)
    · exact (by decide +kernel : Nat.Prime 31)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1677019 : Nat.Prime 1677019 := by
  let F : Finset (ℕ×ℕ) := {(2,1), (3,1), (7,1), (39929,1)}
  apply prime_from_lucas (g := 2) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 3)
    · exact (by decide +kernel : Nat.Prime 7)
    · exact prime_39929
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_324942424281449593 : Nat.Prime 324942424281449593 := by
  let F : Finset (ℕ×ℕ) := {(2,3), (3,1), (17,1), (509,1), (933019,1), (1677019,1)}
  apply prime_from_lucas (g := 5) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 3)
    · exact (by decide +kernel : Nat.Prime 17)
    · exact (by decide +kernel : Nat.Prime 509)
    · exact prime_933019
    · exact prime_1677019
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_407477800048937789623 : Nat.Prime 407477800048937789623 := by
  let F : Finset (ℕ×ℕ) := {(2,1), (3,1), (11,1), (19,1), (324942424281449593,1)}
  apply prime_from_lucas (g := 3) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 3)
    · exact (by decide +kernel : Nat.Prime 11)
    · exact (by decide +kernel : Nat.Prime 19)
    · exact prime_324942424281449593
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_5039 : Nat.Prime 5039 := by
  let F : Finset (ℕ×ℕ) := {(2,1), (11,1), (229,1)}
  apply prime_from_lucas (g := 11) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 11)
    · exact (by decide +kernel : Nat.Prime 229)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_10079 : Nat.Prime 10079 := by
  let F : Finset (ℕ×ℕ) := {(2,1), (5039,1)}
  apply prime_from_lucas (g := 11) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact prime_5039
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_9133 : Nat.Prime 9133 := by
  let F : Finset (ℕ×ℕ) := {(2,2), (3,1), (761,1)}
  apply prime_from_lucas (g := 6) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 3)
    · exact (by decide +kernel : Nat.Prime 761)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_876769 : Nat.Prime 876769 := by
  let F : Finset (ℕ×ℕ) := {(2,5), (3,1), (9133,1)}
  apply prime_from_lucas (g := 7) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 3)
    · exact prime_9133
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_31618624099079 : Nat.Prime 31618624099079 := by
  let F : Finset (ℕ×ℕ) := {(2,1), (1789,1), (10079,1), (876769,1)}
  apply prime_from_lucas (g := 17) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 1789)
    · exact prime_10079
    · exact prime_876769
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_8861 : Nat.Prime 8861 := by
  let F : Finset (ℕ×ℕ) := {(2,2), (5,1), (443,1)}
  apply prime_from_lucas (g := 2) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 5)
    · exact (by decide +kernel : Nat.Prime 443)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_10608557 : Nat.Prime 10608557 := by
  let F : Finset (ℕ×ℕ) := {(2,2), (7,1), (223,1), (1699,1)}
  apply prime_from_lucas (g := 2) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 7)
    · exact (by decide +kernel : Nat.Prime 223)
    · exact (by decide +kernel : Nat.Prime 1699)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_16879 : Nat.Prime 16879 := by
  let F : Finset (ℕ×ℕ) := {(2,1), (3,1), (29,1), (97,1)}
  apply prime_from_lucas (g := 3) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 3)
    · exact (by decide +kernel : Nat.Prime 29)
    · exact (by decide +kernel : Nat.Prime 97)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_100297 : Nat.Prime 100297 := by
  let F : Finset (ℕ×ℕ) := {(2,3), (3,2), (7,1), (199,1)}
  apply prime_from_lucas (g := 13) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 3)
    · exact (by decide +kernel : Nat.Prime 7)
    · exact (by decide +kernel : Nat.Prime 199)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1604753 : Nat.Prime 1604753 := by
  let F : Finset (ℕ×ℕ) := {(2,4), (100297,1)}
  apply prime_from_lucas (g := 3) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact prime_100297
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_41723579 : Nat.Prime 41723579 := by
  let F : Finset (ℕ×ℕ) := {(2,1), (13,1), (1604753,1)}
  apply prime_from_lucas (g := 2) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 13)
    · exact prime_1604753
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_83447159 : Nat.Prime 83447159 := by
  let F : Finset (ℕ×ℕ) := {(2,1), (41723579,1)}
  apply prime_from_lucas (g := 11) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact prime_41723579
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_25353082741699 : Nat.Prime 25353082741699 := by
  let F : Finset (ℕ×ℕ) := {(2,1), (3,2), (16879,1), (83447159,1)}
  apply prime_from_lucas (g := 2) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 3)
    · exact prime_16879
    · exact prime_83447159
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_20939 : Nat.Prime 20939 := by
  let F : Finset (ℕ×ℕ) := {(2,1), (19,2), (29,1)}
  apply prime_from_lucas (g := 2) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 19)
    · exact (by decide +kernel : Nat.Prime 29)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_10948139 : Nat.Prime 10948139 := by
  let F : Finset (ℕ×ℕ) := {(2,1), (23,1), (29,2), (283,1)}
  apply prime_from_lucas (g := 2) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 23)
    · exact (by decide +kernel : Nat.Prime 29)
    · exact (by decide +kernel : Nat.Prime 283)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_6130957841 : Nat.Prime 6130957841 := by
  let F : Finset (ℕ×ℕ) := {(2,4), (5,1), (7,1), (10948139,1)}
  apply prime_from_lucas (g := 3) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 5)
    · exact (by decide +kernel : Nat.Prime 7)
    · exact prime_10948139
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_220714482277 : Nat.Prime 220714482277 := by
  let F : Finset (ℕ×ℕ) := {(2,2), (3,2), (6130957841,1)}
  apply prime_from_lucas (g := 5) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 3)
    · exact prime_6130957841
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_9243081088796207 : Nat.Prime 9243081088796207 := by
  let F : Finset (ℕ×ℕ) := {(2,1), (20939,1), (220714482277,1)}
  apply prime_from_lucas (g := 5) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact prime_20939
    · exact prime_220714482277
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1057372046781162536274034354686893329625329 : Nat.Prime 1057372046781162536274034354686893329625329 := by
  let F : Finset (ℕ×ℕ) := {(2,4), (3,1), (8861,1), (10608557,1), (25353082741699,1), (9243081088796207,1)}
  apply prime_from_lucas (g := 11) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 3)
    · exact prime_8861
    · exact prime_10608557
    · exact prime_25353082741699
    · exact prime_9243081088796207
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_93461639715357977769163558199606896584051237541638188580280321 : Nat.Prime 93461639715357977769163558199606896584051237541638188580280321 := by
  let F : Finset (ℕ×ℕ) := {(2,11), (3,1), (5,1), (7,1), (13,1), (31618624099079,1), (1057372046781162536274034354686893329625329,1)}
  apply prime_from_lucas (g := 43) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 3)
    · exact (by decide +kernel : Nat.Prime 5)
    · exact (by decide +kernel : Nat.Prime 7)
    · exact (by decide +kernel : Nat.Prime 13)
    · exact prime_31618624099079
    · exact prime_1057372046781162536274034354686893329625329
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_6487031809 : Nat.Prime 6487031809 := by
  let F : Finset (ℕ×ℕ) := {(2,14), (3,2), (29,1), (37,1), (41,1)}
  apply prime_from_lucas (g := 7) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 3)
    · exact (by decide +kernel : Nat.Prime 29)
    · exact (by decide +kernel : Nat.Prime 37)
    · exact (by decide +kernel : Nat.Prime 41)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_553309 : Nat.Prime 553309 := by
  let F : Finset (ℕ×ℕ) := {(2,2), (3,1), (7,2), (941,1)}
  apply prime_from_lucas (g := 6) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 3)
    · exact (by decide +kernel : Nat.Prime 7)
    · exact (by decide +kernel : Nat.Prime 941)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_9959563 : Nat.Prime 9959563 := by
  let F : Finset (ℕ×ℕ) := {(2,1), (3,2), (553309,1)}
  apply prime_from_lucas (g := 2) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 3)
    · exact prime_553309
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_518411 : Nat.Prime 518411 := by
  let F : Finset (ℕ×ℕ) := {(2,1), (5,1), (47,1), (1103,1)}
  apply prime_from_lucas (g := 2) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 5)
    · exact (by decide +kernel : Nat.Prime 47)
    · exact (by decide +kernel : Nat.Prime 1103)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_2937316727 : Nat.Prime 2937316727 := by
  let F : Finset (ℕ×ℕ) := {(2,1), (2833,1), (518411,1)}
  apply prime_from_lucas (g := 5) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 2833)
    · exact prime_518411
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_761145015334071629 : Nat.Prime 761145015334071629 := by
  let F : Finset (ℕ×ℕ) := {(2,2), (13,1), (1439,1), (3463,1), (2937316727,1)}
  apply prime_from_lucas (g := 2) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 13)
    · exact (by decide +kernel : Nat.Prime 1439)
    · exact (by decide +kernel : Nat.Prime 3463)
    · exact prime_2937316727
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_188107 : Nat.Prime 188107 := by
  let F : Finset (ℕ×ℕ) := {(2,1), (3,1), (107,1), (293,1)}
  apply prime_from_lucas (g := 3) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 3)
    · exact (by decide +kernel : Nat.Prime 107)
    · exact (by decide +kernel : Nat.Prime 293)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_6269 : Nat.Prime 6269 := by
  let F : Finset (ℕ×ℕ) := {(2,2), (1567,1)}
  apply prime_from_lucas (g := 2) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 1567)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_50153 : Nat.Prime 50153 := by
  let F : Finset (ℕ×ℕ) := {(2,3), (6269,1)}
  apply prime_from_lucas (g := 3) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact prime_6269
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_5227 : Nat.Prime 5227 := by
  let F : Finset (ℕ×ℕ) := {(2,1), (3,1), (13,1), (67,1)}
  apply prime_from_lucas (g := 2) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 3)
    · exact (by decide +kernel : Nat.Prime 13)
    · exact (by decide +kernel : Nat.Prime 67)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_5613799 : Nat.Prime 5613799 := by
  let F : Finset (ℕ×ℕ) := {(2,1), (3,1), (179,1), (5227,1)}
  apply prime_from_lucas (g := 15) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 3)
    · exact (by decide +kernel : Nat.Prime 179)
    · exact prime_5227
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_643620696810643 : Nat.Prime 643620696810643 := by
  let F : Finset (ℕ×ℕ) := {(2,1), (3,2), (127,1), (50153,1), (5613799,1)}
  apply prime_from_lucas (g := 2) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 3)
    · exact (by decide +kernel : Nat.Prime 127)
    · exact prime_50153
    · exact prime_5613799
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_8717008205877092841673 : Nat.Prime 8717008205877092841673 := by
  let F : Finset (ℕ×ℕ) := {(2,3), (3,2), (188107,1), (643620696810643,1)}
  apply prime_from_lucas (g := 10) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 3)
    · exact prime_188107
    · exact prime_643620696810643
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_116928085873074369829035993834596371340386703423373313 : Nat.Prime 116928085873074369829035993834596371340386703423373313 := by
  let F : Finset (ℕ×ℕ) := {(2,16), (3,3), (9959563,1), (761145015334071629,1), (8717008205877092841673,1)}
  apply prime_from_lucas (g := 5) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 3)
    · exact prime_9959563
    · exact prime_761145015334071629
    · exact prime_8717008205877092841673
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_845309 : Nat.Prime 845309 := by
  let F : Finset (ℕ×ℕ) := {(2,2), (17,1), (31,1), (401,1)}
  apply prime_from_lucas (g := 2) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 17)
    · exact (by decide +kernel : Nat.Prime 31)
    · exact (by decide +kernel : Nat.Prime 401)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_9661881871 : Nat.Prime 9661881871 := by
  let F : Finset (ℕ×ℕ) := {(2,1), (3,2), (5,1), (127,1), (845309,1)}
  apply prime_from_lucas (g := 11) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 3)
    · exact (by decide +kernel : Nat.Prime 5)
    · exact (by decide +kernel : Nat.Prime 127)
    · exact prime_845309
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_825753601 : Nat.Prime 825753601 := by
  let F : Finset (ℕ×ℕ) := {(2,19), (3,2), (5,2), (7,1)}
  apply prime_from_lucas (g := 23) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 3)
    · exact (by decide +kernel : Nat.Prime 5)
    · exact (by decide +kernel : Nat.Prime 7)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_2821517 : Nat.Prime 2821517 := by
  let F : Finset (ℕ×ℕ) := {(2,2), (449,1), (1571,1)}
  apply prime_from_lucas (g := 2) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 449)
    · exact (by decide +kernel : Nat.Prime 1571)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_31065037602817 : Nat.Prime 31065037602817 := by
  let F : Finset (ℕ×ℕ) := {(2,19), (3,1), (7,1), (2821517,1)}
  apply prime_from_lucas (g := 5) F
  · decide +kernel
  · intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by decide +kernel : Nat.Prime 2)
    · exact (by decide +kernel : Nat.Prime 3)
    · exact (by decide +kernel : Nat.Prime 7)
    · exact prime_2821517
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
theorem seven_path_indices {v p : ℕ} {S : Finset ℕ}
    (index : v ∈ ({6,7,8,10,14,16,17} : Finset ℕ)) : ¬ SeedSupport v p S := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at index
  rcases index with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply path_excludes_seed_support (start := 274177)
    · exact fermat_dvd_from_mod (d := 274177) (v := 6) (by decide +kernel)
    · refine SeedPath.primeStep (m := 137089) prime_274177 (by decide) (by decide +kernel) ?_
      refine SeedPath.primeStep (m := 13709) prime_137089 (by decide) (by decide +kernel) ?_
      exact SeedPath.endFactor (m := 13709) (by decide) (by decide) (by decide)
        (seed_coprime_from_mod (v := 6) (by decide +kernel))
  · apply path_excludes_seed_support (start := 5704689200685129054721)
    · exact fermat_dvd_from_mod (d := 5704689200685129054721) (v := 7) (by decide +kernel)
    · refine SeedPath.primeStep (m := 407477800048937789623) prime_5704689200685129054721 (by decide) (by decide +kernel) ?_
      refine SeedPath.primeStep (m := 59) prime_407477800048937789623 (by decide) (by decide +kernel) ?_
      exact SeedPath.endFactor (m := 59) (by decide) (by decide) (by decide)
        (seed_coprime_from_mod (v := 7) (by decide +kernel))
  · apply path_excludes_seed_support (start := 93461639715357977769163558199606896584051237541638188580280321)
    · exact fermat_dvd_from_mod (d := 93461639715357977769163558199606896584051237541638188580280321) (v := 8) (by decide +kernel)
    · refine SeedPath.primeStep (m := 6813678835133) prime_93461639715357977769163558199606896584051237541638188580280321 (by decide) (by decide +kernel) ?_
      exact SeedPath.endFactor (m := 6813678835133) (by decide) (by decide) (by decide)
        (seed_coprime_from_mod (v := 8) (by decide +kernel))
  · apply path_excludes_seed_support (start := 6487031809)
    · exact fermat_dvd_from_mod (d := 6487031809) (v := 10) (by decide +kernel)
    · refine SeedPath.primeStep (m := 92671883) prime_6487031809 (by decide) (by decide +kernel) ?_
      exact SeedPath.endFactor (m := 92671883) (by decide) (by decide) (by decide)
        (seed_coprime_from_mod (v := 10) (by decide +kernel))
  · apply path_excludes_seed_support (start := 116928085873074369829035993834596371340386703423373313)
    · exact fermat_dvd_from_mod (d := 116928085873074369829035993834596371340386703423373313) (v := 14) (by decide +kernel)
    · refine SeedPath.primeStep (m := 9661881871) prime_116928085873074369829035993834596371340386703423373313 (by decide) (by decide +kernel) ?_
      refine SeedPath.primeStep (m := 603867617) prime_9661881871 (by decide) (by decide +kernel) ?_
      exact SeedPath.endFactor (m := 603867617) (by decide) (by decide) (by decide)
        (seed_coprime_from_mod (v := 14) (by decide +kernel))
  · apply path_excludes_seed_support (start := 825753601)
    · exact fermat_dvd_from_mod (d := 825753601) (v := 16) (by decide +kernel)
    · refine SeedPath.primeStep (m := 113) prime_825753601 (by decide) (by decide +kernel) ?_
      exact SeedPath.endFactor (m := 113) (by decide) (by decide) (by decide)
        (seed_coprime_from_mod (v := 16) (by decide +kernel))
  · apply path_excludes_seed_support (start := 31065037602817)
    · exact fermat_dvd_from_mod (d := 31065037602817) (v := 17) (by decide +kernel)
    · refine SeedPath.primeStep (m := 67) prime_31065037602817 (by decide) (by decide +kernel) ?_
      refine SeedPath.primeStep (m := 17) (by decide +kernel : Nat.Prime 67) (by decide) (by decide +kernel) ?_
      exact SeedPath.endFactor (m := 17) (by decide) (by decide) (by decide)
        (seed_coprime_from_mod (v := 17) (by decide +kernel))

end Erdos1052FermatProgression

#print axioms Erdos1052FermatProgression.seven_path_indices
