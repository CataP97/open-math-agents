import Combined

/-! Explicit value for the placeholder in Erdős #643(i). -/

namespace OMA

noncomputable def answer (t n : ℕ) : ℝ :=
  if t = 1 then (n : ℝ)
  else if t = 2 then (n : ℝ)^(3/2 : ℝ)/2
  else (n.choose (t-1) : ℝ)

theorem solution :
    _root_.Erdos643.erdos_643.parts.i.answer = answer →
      type_of% @_root_.Erdos643.erdos_643.parts.i := by
  intro h
  rw [h]
  exact Erdos643SmallRanks.parts_i_explicit

end OMA
