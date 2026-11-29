import KernelCertificate
import TailBounds

/-! The rational tail bound gives exactly the integer cutoff used by the
checked search. -/

namespace Erdos1052KernelBound

private theorem scale_positive : 0 < (scale : ℚ) := by norm_num [scale]

theorem rational_gap {s : PrefixState} (hden : 0 < s.denominator)
    (hle : s.numerator ≤ 2 * s.denominator) (hg : 0 < gapNumerator s) :
    (gapNumerator s : ℚ) / ((s.denominator : ℚ) * scale) =
      2 - (s.numerator : ℚ) / s.denominator - 12 / scale := by
  have hcut : 12*s.denominator ≤ (2*s.denominator-s.numerator)*scale := by
    unfold gapNumerator at hg
    omega
  have hd : 0 < (s.denominator : ℚ) := by exact_mod_cast hden
  have g : (gapNumerator s : ℚ) =
      (2*(s.denominator : ℚ)-(s.numerator : ℚ))*scale-12*(s.denominator : ℚ) := by
    simp only [gapNumerator, Nat.cast_sub hcut, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
  rw [g]
  field_simp [hd.ne', scale_positive.ne']

theorem integer_cutoff_of_loss {s : PrefixState} {p : ℕ}
    (hden : 0 < s.denominator) (hle : s.numerator ≤ 2 * s.denominator)
    (hg : 0 < gapNumerator s) (hp : 1 < p)
    (loss : 2*(1-(2*(s.heads.length:ℚ)/((p:ℚ)-1)+8/((p:ℚ)+1)+6/(scale:ℚ))) ≤
      (s.numerator:ℚ)/s.denominator) :
    p ≤ cutoff s := by
  have hd : 0 < (s.denominator : ℚ) := by exact_mod_cast hden
  have gp : 0 < (gapNumerator s : ℚ) := by exact_mod_cast hg
  have pp : 1 < (p : ℚ) := by exact_mod_cast hp
  have eqgap := rational_gap hden hle hg
  have positive : 0 < 2 - (s.numerator : ℚ)/s.denominator - 2*(6/(scale:ℚ)) := by
    have h : 0 < (gapNumerator s : ℚ) / ((s.denominator : ℚ)*scale) :=
      div_pos gp (mul_pos hd scale_positive)
    rw [eqgap] at h
    have eq : 2 * (6 / (scale : ℚ)) = 12 / (scale : ℚ) := by ring
    rwa [eq]
  have h := new_prime_cutoff pp positive loss
  have eqerr : 2 * (6 / (scale : ℚ)) = 12 / (scale : ℚ) := by ring
  rw [eqerr, ← eqgap] at h
  let num : ℕ := (4*s.heads.length+16)*s.denominator*scale
  have ratio : (4*(s.heads.length:ℚ)+16) /
      ((gapNumerator s : ℚ)/((s.denominator : ℚ)*scale)) =
        (num:ℚ)/(gapNumerator s:ℚ) := by
    dsimp [num]
    push_cast
    field_simp [gp.ne', hd.ne', scale_positive.ne']
  rw [ratio] at h
  have lower : ((p - 1 : ℕ) : ℚ) ≤ (num : ℚ) / (gapNumerator s : ℚ) := by
    rw [Nat.cast_sub hp.le, Nat.cast_one]
    linarith
  have hmul : (p-1)*gapNumerator s ≤ num := by
    exact_mod_cast (le_div_iff₀ gp).mp lower
  have hdiv : p-1 ≤ num/gapNumerator s := (Nat.le_div_iff_mul_le hg).mpr hmul
  change p ≤ 1 + num/gapNumerator s
  omega

#print axioms rational_gap
#print axioms integer_cutoff_of_loss

end Erdos1052KernelBound
