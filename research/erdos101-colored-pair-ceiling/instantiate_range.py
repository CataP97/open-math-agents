"""Form the restricted-density statement from the registered H2 source."""

import hashlib
from pathlib import Path


STAGE = Path(__file__).parent
PARENT = "OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1"
raw = (STAGE / "parent.lean").read_bytes()
assert hashlib.sha256(raw).hexdigest() == (STAGE / "parent-digest.txt").read_text().strip()
source = raw.decode()
block = source[source.index("def H2 : Prop :="):source.index("theorem main")].strip()
assert block.count("0 < μ → ∃ η") == 1
small = block.replace("def H2", "def SmallDensity", 1)
small = small.replace("0 < μ → ∃ η", "0 < μ → μ ≤ (1/15 : ℝ) → ∃ η", 1)
head = f"""import MarkedFourLines
import OMAReductions.{PARENT.removeprefix("OMA.")}

/-! Only the density range at most one fifteenth is needed in registered H2. -/

namespace Erdos101ColorPairs

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped Classical

{small}
"""
proof = f"""
theorem registered_from_small_density (small : SmallDensity) : {PARENT}.H2 := by
  intro μ hμ
  by_cases le : μ ≤ (1/15 : ℝ)
  · exact small μ hμ le
  · refine ⟨1, by norm_num, 1, ?_⟩
    intro S hS _noncollinear _melchior T g b _disjoint lineInj rich colored coeff dense
    have pos : S.Nonempty := card_pos.mp (by omega)
    exact False.elim (infeasible_above_one_fifteenth pos (lt_of_not_ge le) g b lineInj
      (fun e he => (rich e he).2.2.2) colored coeff dense)

end Erdos101ColorPairs

#print axioms Erdos101ColorPairs.registered_from_small_density
"""
(STAGE / "DensityRange.lean").write_text(head + proof)
