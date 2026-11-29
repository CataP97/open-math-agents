import EntropyLoss
import EntropyToForm
import WordCount

/-! The local entropy coefficient and the resulting affine line bound. -/

namespace Erdos101FourAlphabet

open scoped BigOperators Classical
open Real Erdos101Entropy

def row : Fin 4 ⊕ Bool → Pattern
  | .inl a => ⟨fun _ => a, Or.inl fun _ => rfl⟩
  | .inr false => ⟨id, Or.inr (Or.inl rfl)⟩
  | .inr true => ⟨Fin.rev, Or.inr (Or.inr rfl)⟩

private lemma row_injective : Function.Injective row := by
  have inj : ∀ a b : Fin 4 ⊕ Bool, (row a).val = (row b).val → a = b := by
    decide +kernel
  exact fun a b h => inj a b (congrArg Subtype.val h)

private lemma row_surjective : Function.Surjective row := by
  rintro ⟨w,hw⟩
  rcases hw with fixed|id|rev
  · exact ⟨.inl (w 0), Subtype.ext (funext fun j => (fixed j).symm)⟩
  · exact ⟨.inr false, Subtype.ext id.symm⟩
  · exact ⟨.inr true, Subtype.ext rev.symm⟩

noncomputable def rowEquiv : (Fin 4 ⊕ Bool) ≃ Pattern :=
  Equiv.ofBijective row ⟨row_injective,row_surjective⟩

private lemma row_sum (g : Pattern → ℝ) :
    (∑ r, g r) = (∑ a : Fin 4, g (row (.inl a))) +
      g (row (.inr false)) + g (row (.inr true)) := by
  rw [← rowEquiv.sum_comp g, Fintype.sum_sum_type]
  change ((∑ a : Fin 4, g (row (.inl a))) + ∑ b : Bool, g (row (.inr b))) = _
  rw [Fintype.univ_bool]
  simp only [Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true, Finset.sum_insert,
    Finset.sum_singleton]
  ring

private lemma projected_mass (p : Pattern → ℝ) (i a : Fin 4) :
    push (fun e => symbol e i) p a =
      p (row (.inl a)) + (if i=a then p (row (.inr false)) else 0) +
        (if i.rev=a then p (row (.inr true)) else 0) := by
  unfold push
  rw [row_sum]
  simp [symbol,row,eq_comm]
  split <;> simp_all

private lemma sum4 (f : Fin 4 → ℝ) :
    (∑ i, f i) = f 0+f 1+f 2+f 3 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change f 0+(f 1+(f 2+f 3)) = _
  ring

private lemma projected_phi (p : Pattern → ℝ) (i : Fin 4) :
    (∑ a, phi (push (fun e => symbol e i) p a)) =
      (∑ a : Fin 4, phi (p (row (.inl a)))) +
        phi (p (row (.inr false))) + phi (p (row (.inr true))) +
        loss (p (row (.inl i))) (p (row (.inr false))) +
        loss (p (row (.inl i.rev))) (p (row (.inr true))) := by
  have r0 : (0 : Fin 4).rev = 3 := by decide
  have r1 : (1 : Fin 4).rev = 2 := by decide
  have r2 : (2 : Fin 4).rev = 1 := by decide
  have r3 : (3 : Fin 4).rev = 0 := by decide
  rw [sum4,sum4]
  have choices (j : Fin 4) : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by fin_cases j <;> decide
  rcases choices i with rfl|rfl|rfl|rfl <;>
    norm_num [projected_mass,r0,r1,r2,r3,Fin.ext_iff,loss] <;> ring

private theorem chord {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) :
    (11/8 : ℝ)*min (s*log 4) ((1-s)*log 2) ≤ binEntropy s := by
  have logs : log 4 = 2 * log 2 := by rw [show (4 : ℝ) = 2^2 by norm_num,log_pow]; norm_num
  rw [logs]
  have third : (11/12 : ℝ)*log 2 ≤ binEntropy (1/3 : ℝ) := by
    have n : (2 : ℝ)^19 ≤ 3^12 := by norm_num
    have h := log_le_log (by positivity : 0 < (2:ℝ)^19) n
    rw [log_pow,log_pow] at h
    have formula := loss_as_entropy (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 2)
    norm_num [loss,phi] at formula
    norm_num at h
    linarith only [h,formula]
  have midpoint : (1/3 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num,by norm_num⟩
  by_cases left : s ≤ 1/3
  · have c := strictConcave_binEntropy.concaveOn.2 (show (0:ℝ) ∈ Set.Icc 0 1 by simp)
      midpoint (show 0 ≤ 1-3*s by linarith) (show 0 ≤ 3*s by positivity)
      (show 1-3*s+3*s=1 by ring)
    simp only [smul_eq_mul,binEntropy_zero,mul_zero,zero_add] at c
    rw [show 3*s*(1/3:ℝ)=s by ring] at c
    have lo := mul_le_mul_of_nonneg_left third (show 0 ≤ 3*s by positivity)
    have mn := mul_le_mul_of_nonneg_left (min_le_left (s*(2*log 2)) ((1-s)*log 2))
      (by norm_num : (0:ℝ) ≤ 11/8)
    nlinarith only [c,lo,mn]
  · have c := strictConcave_binEntropy.concaveOn.2 midpoint (show (1:ℝ) ∈ Set.Icc 0 1 by simp)
      (show 0 ≤ (3/2)*(1-s) by positivity) (show 0 ≤ 1-(3/2)*(1-s) by linarith)
      (show (3/2)*(1-s)+(1-(3/2)*(1-s))=1 by ring)
    simp only [smul_eq_mul,binEntropy_one,mul_zero,add_zero,mul_one] at c
    rw [show (3/2)*(1-s)*(1/3:ℝ)+(1-(3/2)*(1-s))=s by ring] at c
    have lo := mul_le_mul_of_nonneg_left third (show 0 ≤ (3/2)*(1-s) by positivity)
    have mn := mul_le_mul_of_nonneg_left (min_le_right (s*(2*log 2)) ((1-s)*log 2))
      (by norm_num : (0:ℝ) ≤ 11/8)
    nlinarith only [c,lo,mn]

private lemma loss_bound {a b c d y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hy : 0 ≤ y) (hz : 0 ≤ z) (total : a+b+c+d+y+z=1) :
    loss a y+loss b y+loss c y+loss d y+
      (loss a z+loss b z+loss c z+loss d z) ≤
      (35/27 : ℝ) * (-(phi a+phi b+phi c+phi d+phi y+phi z)) := by
  let s := a+b+c+d
  let H := -(phi a+phi b+phi c+phi d+phi y+phi z)
  let C := phi s-phi a-phi b-phi c-phi d
  let D := loss y z
  let J := loss a y+loss b y+loss c y+loss d y+(loss a z+loss b z+loss c z+loss d z)
  change J ≤ (35/27 : ℝ)*H
  have sn : 0 ≤ s := by dsimp [s]; positivity
  have s1 : s+y+z=1 := total
  have cap : s ≤ 1 := by linarith
  have g := phi_glue sn hy hz
  rw [s1,phi_one,add_zero] at g
  have st : J ≤ H+C := by
    have sy := star ha hb hc hd hy
    have sz := star ha hb hc hd hz
    change _ ≤ phi (s+y)-phi a-phi b-phi c-phi d-phi y at sy
    change _ ≤ phi (s+z)-phi a-phi b-phi c-phi d-phi z at sz
    dsimp only [J,H,C]
    linarith
  have sq : J ≤ H+D := by
    have x := square ha hb hy hz
    have w := square hc hd hy hz
    have g' := phi_glue (add_nonneg hy hz) (add_nonneg ha hb) (add_nonneg hc hd)
    rw [show y+z+(a+b)+(c+d)=1 by linarith,phi_one,add_zero] at g'
    rw [show y+z+(a+b)=a+b+y+z by ring, show y+z+(c+d)=c+d+y+z by ring] at g'
    dsimp only [J,H,D,loss]
    dsimp only [loss] at x w
    linarith
  have capC : C ≤ s*log 4 := by
    have u := loss_upper ha hb
    have v := loss_upper hc hd
    have w := loss_upper (add_nonneg ha hb) (add_nonneg hc hd)
    have log4 : log 4 = 2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num
    dsimp only [loss] at u v w
    rw [show a+b+(c+d)=a+b+c+d by ring] at w
    dsimp only [C,s]
    rw [log4]
    nlinarith only [u,v,w]
  have capD : D ≤ (1-s)*log 2 := by
    rw [show 1-s=y+z by linarith]
    exact loss_upper hy hz
  have chain : H=binEntropy s+C+D := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_eq_neg]
    change H = -phi s + -phi (1-s) + C + D
    rw [show 1-s=y+z by linarith]
    unfold H C D loss
    ring
  have low := chord sn cap
  have mc := min_le_left C D
  have md := min_le_right C D
  have comp := mul_le_mul_of_nonneg_left (min_le_min capC capD) (by norm_num : (0:ℝ) ≤ 11/8)
  have defic : J-H ≤ min C D := le_min (by linarith) (by linarith)
  linarith

/-- The six allowed coordinate patterns satisfy a strict entropy improvement
over the coefficient 8/3. -/
theorem six_row_entropy (p : Pattern → ℝ) (hp : ∀ w, 0 ≤ p w) (total : (∑ w, p w)=1) :
    (73/27 : ℝ)*entropy p ≤ ∑ i : Fin 4, entropy (push (fun e => symbol e i) p) := by
  let a := p (row (.inl 0))
  let b := p (row (.inl 1))
  let c := p (row (.inl 2))
  let d := p (row (.inl 3))
  let y := p (row (.inr false))
  let z := p (row (.inr true))
  have rs : (∑ j : Fin 4, p (row (.inl j))) = a+b+c+d := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change a+(b+(c+d)) = a+b+c+d
    ring
  have t : a+b+c+d+y+z=1 := by
    rw [row_sum,rs] at total
    exact total
  have bound := loss_bound (a:=a) (b:=b) (c:=c) (d:=d) (y:=y) (z:=z)
    (hp _) (hp _) (hp _) (hp _) (hp _) (hp _) t
  have h : entropy p = -(phi a+phi b+phi c+phi d+phi y+phi z) := by
    change -(∑ w, phi (p w)) = _
    rw [row_sum]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change -(phi a+(phi b+(phi c+phi d))+phi y+phi z) = _
    ring
  have r0 : (0 : Fin 4).rev = 3 := by decide
  have r1 : (1 : Fin 4).rev = 2 := by decide
  have r2 : (2 : Fin 4).rev = 1 := by decide
  have r3 : (3 : Fin 4).rev = 0 := by decide
  have ent (i : Fin 4) :
      entropy (push (fun e => symbol e i) p) =
        entropy p -
          loss (p (row (.inl i))) y - loss (p (row (.inl i.rev))) z := by
    change -(∑ j, phi (push (fun e => symbol e i) p j)) = _
    rw [projected_phi,h]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change -((phi a+(phi b+(phi c+phi d)))+phi y+phi z+
      loss (p (row (.inl i))) y+loss (p (row (.inl i.rev))) z) = _
    ring
  rw [h]
  simp only [ent, h, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change _ ≤
    (-(phi a+phi b+phi c+phi d+phi y+phi z)-loss a y-loss (p (row (.inl (0:Fin 4).rev))) z)+
    ((-(phi a+phi b+phi c+phi d+phi y+phi z)-loss b y-loss (p (row (.inl (1:Fin 4).rev))) z)+
    ((-(phi a+phi b+phi c+phi d+phi y+phi z)-loss c y-loss (p (row (.inl (2:Fin 4).rev))) z)+
      (-(phi a+phi b+phi c+phi d+phi y+phi z)-loss d y-loss (p (row (.inl (3:Fin 4).rev))) z)))
  rw [r0,r1,r2,r3]
  change _ ≤
    (-(phi a+phi b+phi c+phi d+phi y+phi z)-loss a y-loss d z)+
    ((-(phi a+phi b+phi c+phi d+phi y+phi z)-loss b y-loss c z)+
    ((-(phi a+phi b+phi c+phi d+phi y+phi z)-loss c y-loss b z)+
      (-(phi a+phi b+phi c+phi d+phi y+phi z)-loss d y-loss a z)))
  linarith only [bound]

theorem local_73_over_27 : LocalBound (73/27 : ℝ) :=
  of_entropy symbol (by norm_num) six_row_entropy

/-- In arbitrary dimension, four available values per coordinate imply
n + 2L ≤ n^(108/73) for actual affine lines. -/
theorem four_alphabet_108_over_73 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset (ι → ℝ)) (T : Finset (Set (ι → ℝ)))
    (cap : ∀ i, (S.image (fun x => x i)).card ≤ 4)
    (lines : ∀ L∈T, ∃ a v : ι → ℝ, v ≠ 0 ∧ L=Set.range (pointAt a v))
    (rich : ∀ L∈T, 4 ≤ (S.filter (fun p => p∈L)).card) :
    (S.card : ℝ) + 2*(T.card : ℝ) ≤ (S.card : ℝ) ^ (108/73 : ℝ) := by
  have h := four_alphabet_affine_tensor (by norm_num) local_73_over_27 S T cap lines rich
  rwa [show (4:ℝ)/(73/27)=108/73 by norm_num] at h

end Erdos101FourAlphabet

#print axioms Erdos101FourAlphabet.six_row_entropy
#print axioms Erdos101FourAlphabet.local_73_over_27
#print axioms Erdos101FourAlphabet.four_alphabet_108_over_73
