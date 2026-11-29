import SharpBlockDesign

/-! The finite incidences for the Desargues obstruction in the base design. -/

namespace Erdos101ColorPairs

private def firstTriangle : Fin 3 → BasePoint := ![(1,2),(1,1),(2,0)]
private def secondTriangle : Fin 3 → BasePoint := ![(2,2),(0,4),(1,3)]
private def connectorBlock : Fin 3 → BasePoint := ![(0,0),(0,4),(1,3)]
private def sideVertices : Fin 3 → Fin 3 × Fin 3 := ![(0,1),(0,2),(1,2)]
private def firstSideBlock : Fin 3 → BasePoint := ![(1,1),(2,0),(2,4)]
private def secondSideBlock : Fin 3 → BasePoint := ![(2,2),(2,1),(1,2)]
private def sideIntersection : Fin 3 → BasePoint := ![(2,3),(2,1),(2,4)]

/-- The center and corresponding side intersections are present in the
listed blocks. The forced line through the three intersections would add
a fifth point to the block at (2,3). -/
theorem desargues_data :
    ((0,0) :: List.ofFn firstTriangle ++ List.ofFn secondTriangle).Nodup ∧
    Function.Injective connectorBlock ∧
    (∀ i : Fin 3, (0,0) ∈ baseBlock (connectorBlock i) ∧
      firstTriangle i ∈ baseBlock (connectorBlock i) ∧
      secondTriangle i ∈ baseBlock (connectorBlock i)) ∧
    (∀ i : Fin 3, firstSideBlock i ≠ secondSideBlock i ∧
      firstTriangle (sideVertices i).1 ∈ baseBlock (firstSideBlock i) ∧
      firstTriangle (sideVertices i).2 ∈ baseBlock (firstSideBlock i) ∧
      secondTriangle (sideVertices i).1 ∈ baseBlock (secondSideBlock i) ∧
      secondTriangle (sideVertices i).2 ∈ baseBlock (secondSideBlock i) ∧
      sideIntersection i ∈ baseBlock (firstSideBlock i) ∧
      sideIntersection i ∈ baseBlock (secondSideBlock i)) ∧
    (firstTriangle 2 ∉ baseBlock (firstSideBlock 0)) ∧
    (secondTriangle 2 ∉ baseBlock (secondSideBlock 0)) ∧
    Function.Injective sideIntersection ∧
    (baseBlock (2,3)).card = 4 ∧
    sideIntersection 0 ∈ baseBlock (2,3) ∧ sideIntersection 2 ∈ baseBlock (2,3) ∧
    sideIntersection 1 ∉ baseBlock (2,3) := by
  decide +kernel

end Erdos101ColorPairs

#print axioms Erdos101ColorPairs.desargues_data
