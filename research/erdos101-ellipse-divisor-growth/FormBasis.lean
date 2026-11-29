import EllipseCounting

/-! A primitive direction determines a bounded discriminant residue. -/

namespace Erdos101IntegralEllipses

def combination (p q : IntPoint) (s t : ℤ) : IntPoint :=
  (s*p.1+t*q.1,s*p.2+t*q.2)

theorem form_combination (F : Form) (p q : IntPoint) (s t : ℤ) :
    F.eval (combination p q s t) =
      F.eval p*s^2+F.linear p q*s*t+F.eval q*t^2 := by
  unfold combination Form.eval Form.linear
  ring

theorem determinant_combination (p q : IntPoint) (s t : ℤ) :
    determinant p (combination p q s t)=t*determinant p q := by
  unfold determinant combination
  ring

def bezoutSecond (p : IntPoint) : IntPoint :=
  (-Int.gcdB p.1 p.2,Int.gcdA p.1 p.2)

theorem bezout_second_det {p : IntPoint} (primitive : Int.gcd p.1 p.2=1) :
    determinant p (bezoutSecond p)=1 := by
  have bez := Int.gcd_eq_gcd_ab p.1 p.2
  rw [primitive] at bez
  unfold determinant bezoutSecond
  linear_combination -bez

def normalSecond (F : Form) (p : IntPoint) : IntPoint :=
  let w := bezoutSecond p
  combination p w (-(F.linear p w/(2*F.eval p))) 1

theorem normal_second_det {F : Form} {p : IntPoint} (primitive : Int.gcd p.1 p.2=1) :
    determinant p (normalSecond F p)=1 := by
  unfold normalSecond
  rw [determinant_combination,bezout_second_det primitive,one_mul]

theorem linear_second_shift (F : Form) (p q : IntPoint) (s : ℤ) :
    F.linear p (combination p q s 1)=F.linear p q+2*F.eval p*s := by
  unfold Form.linear Form.eval combination
  ring

theorem normal_second_residue (F : Form) (p : IntPoint) :
    F.linear p (normalSecond F p) = F.linear p (bezoutSecond p)%(2*F.eval p) := by
  unfold normalSecond
  rw [linear_second_shift]
  have eq := Int.emod_add_mul_ediv (F.linear p (bezoutSecond p)) (2*F.eval p)
  linear_combination -eq

theorem gram_unimodular {F : Form} {p q : IntPoint} (basis : determinant p q=1) :
    4*F.eval p*F.eval q-(F.linear p q)^2=F.discriminant := by
  have gram := gram_identity F p q
  rw [basis,one_pow,mul_one] at gram
  calc
    _ = 4*F.eval q*F.eval p-(F.linear p q)^2 := by ring
    _ = F.discriminant := gram

theorem normal_second_congruence {F : Form} {p : IntPoint} (mpos : 0 < F.eval p)
    (primitive : Int.gcd p.1 p.2=1) :
    let B := F.linear p (normalSecond F p)
    0 ≤ B ∧ B < 2*F.eval p ∧ 4*F.eval p∣B^2+F.discriminant := by
  dsimp only
  have pos : 0 < 2*F.eval p := by omega
  have res := normal_second_residue F p
  refine ⟨by rw [res]; exact Int.emod_nonneg _ pos.ne',
    by rw [res]; exact Int.emod_lt_of_pos _ pos, ?_⟩
  refine ⟨F.eval (normalSecond F p),?_⟩
  have h := gram_unimodular (F:=F) (normal_second_det (F:=F) primitive)
  omega

theorem basis_coordinates {p q : IntPoint} (basis : determinant p q=1) (v : IntPoint) :
    combination p q (determinant v q) (determinant p v)=v := by
  unfold determinant at basis
  apply Prod.ext
  · unfold combination determinant
    dsimp only
    linear_combination v.1*basis
  · unfold combination determinant
    dsimp only
    linear_combination v.2*basis

theorem equal_normal_coefficients {F : Form} {p r : IntPoint} (positive : 0 < F.eval p)
    (pPrim : Int.gcd p.1 p.2=1) (rPrim : Int.gcd r.1 r.2=1) (norm : F.eval p=F.eval r)
    (res : F.linear p (normalSecond F p)=F.linear r (normalSecond F r)) :
    F.eval (normalSecond F p)=F.eval (normalSecond F r) := by
  have first := gram_unimodular (F:=F) (normal_second_det (F:=F) pPrim)
  have second := gram_unimodular (F:=F) (normal_second_det (F:=F) rPrim)
  rw [←norm,←res] at second
  have vanishes : (4*F.eval p)*(F.eval (normalSecond F p)-F.eval (normalSecond F r))=0 :=
    by linear_combination first-second
  exact sub_eq_zero.mp ((mul_eq_zero.mp vanishes).resolve_left (by positivity))

def basisMap (p q r s v : IntPoint) : IntPoint :=
  combination r s (determinant v q) (determinant p v)

theorem normal_basis_preserves {F : Form} {p r : IntPoint} (positive : 0 < F.eval p)
    (pPrim : Int.gcd p.1 p.2=1) (rPrim : Int.gcd r.1 r.2=1)
    (norm : F.eval p=F.eval r)
    (res : F.linear p (normalSecond F p)=F.linear r (normalSecond F r)) (v : IntPoint) :
    F.eval (basisMap p (normalSecond F p) r (normalSecond F r) v)=F.eval v := by
  unfold basisMap
  have constant := equal_normal_coefficients positive pPrim rPrim norm res
  rw [form_combination,←norm,←res,←constant,←form_combination,
    basis_coordinates (normal_second_det (F:=F) pPrim)]

end Erdos101IntegralEllipses

#print axioms Erdos101IntegralEllipses.normal_second_det
#print axioms Erdos101IntegralEllipses.normal_second_congruence
#print axioms Erdos101IntegralEllipses.equal_normal_coefficients
#print axioms Erdos101IntegralEllipses.normal_basis_preserves
