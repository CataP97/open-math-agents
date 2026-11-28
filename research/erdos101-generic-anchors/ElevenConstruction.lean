import ParabolaRecovery

/-! A rational construction of four secant intersections on one line. -/

namespace Erdos101ElevenAbscissae

abbrev ParameterIndex := Fin 2 ⊕ (Fin 4 × Fin 3)

private def slope {R : Type*} (v : ParameterIndex → R) : R := v (.inl 0)
private def intercept {R : Type*} (v : ParameterIndex → R) : R := v (.inl 1)
private def seed {R : Type*} (v : ParameterIndex → R) (g : Fin 4) (i : Fin 3) : R :=
  v (.inr (g,i))

private def intersectionNum {R : Type*} [CommRing R] (v : ParameterIndex → R) (g : Fin 4) : R :=
  intercept v + seed v g 0 * seed v g 1

private def intersectionDen {R : Type*} [CommRing R] (v : ParameterIndex → R) (g : Fin 4) : R :=
  seed v g 0 + seed v g 1 - slope v

private def anchorNum {R : Type*} [CommRing R] (v : ParameterIndex → R) (g : Fin 4) : Fin 4 → R :=
  Fin.snoc (seed v g)
    ((slope v-seed v g 2)*intersectionNum v g + intercept v*intersectionDen v g)

private def anchorDen {R : Type*} [CommRing R] (v : ParameterIndex → R) (g : Fin 4) : Fin 4 → R :=
  Fin.snoc (fun _ : Fin 3 => 1) (intersectionNum v g-seed v g 2*intersectionDen v g)

private def offLineNumerator {R : Type*} [CommRing R]
    (v : ParameterIndex → R) (g i : Fin 4) : R :=
  (anchorNum v g i)^2 - slope v*anchorNum v g i*anchorDen v g i -
    intercept v*(anchorDen v g i)^2

private def intersectionValue {K : Type*} [Field K] (v : ParameterIndex → K) (g : Fin 4) : K :=
  intersectionNum v g / intersectionDen v g

private def anchorValue {K : Type*} [Field K] (v : ParameterIndex → K) (g i : Fin 4) : K :=
  anchorNum v g i / anchorDen v g i

private theorem anchorValue_castSucc {K : Type*} [Field K] (v : ParameterIndex → K)
    (g : Fin 4) (i : Fin 3) : anchorValue v g i.castSucc = seed v g i := by
  simp [anchorValue,anchorNum,anchorDen]

private theorem anchorValue_last {K : Type*} [Field K] (v : ParameterIndex → K)
    (g : Fin 4) :
    anchorValue v g (Fin.last 3) =
      ((slope v-seed v g 2)*intersectionNum v g + intercept v*intersectionDen v g) /
        (intersectionNum v g-seed v g 2*intersectionDen v g) := by
  simp only [anchorValue,anchorNum,anchorDen,Fin.snoc_last]

private def sample : ParameterIndex → ℚ
  | .inl j => if j=0 then 0 else 1
  | .inr ⟨g,i⟩ => 2 + 3*(g.val : ℚ) + (i.val : ℚ)

private theorem sample_intersection_den : ∀ g, intersectionDen sample g ≠ 0 := by decide +kernel
private theorem sample_anchor_den : ∀ g i, anchorDen sample g i ≠ 0 := by decide +kernel
private theorem sample_intersection_inj : Function.Injective (intersectionValue sample) := by
  decide +kernel
private theorem sample_anchor_inj :
    Function.Injective (fun p : Fin 4 × Fin 4 => anchorValue sample p.1 p.2) := by decide +kernel
private theorem sample_off_line : ∀ g i, offLineNumerator sample g i ≠ 0 := by decide +kernel

section Map

variable {R S : Type*} [CommRing R] [CommRing S]
variable (f : R →+* S) (v : ParameterIndex → R)

@[simp] private theorem map_intersectionNum (g : Fin 4) :
    f (intersectionNum v g) = intersectionNum (f ∘ v) g := by
  simp [intersectionNum,intercept,seed]

@[simp] private theorem map_intersectionDen (g : Fin 4) :
    f (intersectionDen v g) = intersectionDen (f ∘ v) g := by
  simp [intersectionDen,slope,seed]

@[simp] private theorem map_anchorNum (g i : Fin 4) :
    f (anchorNum v g i) = anchorNum (f ∘ v) g i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [anchorNum,Fin.snoc_last,map_add,map_mul,map_sub,map_intersectionNum,
      map_intersectionDen,slope,intercept,seed,Function.comp_apply]
  · simp [anchorNum,seed]

@[simp] private theorem map_anchorDen (g i : Fin 4) :
    f (anchorDen v g i) = anchorDen (f ∘ v) g i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [anchorDen,Fin.snoc_last,map_sub,map_mul,map_intersectionNum,
      map_intersectionDen,seed,Function.comp_apply]
  · simp [anchorDen]

@[simp] private theorem map_offLineNumerator (g i : Fin 4) :
    f (offLineNumerator v g i) = offLineNumerator (f ∘ v) g i := by
  simp [offLineNumerator,slope,intercept]

end Map

private noncomputable def polynomialVariables : ParameterIndex → MvPolynomial ParameterIndex ℚ := MvPolynomial.X

@[simp] private theorem evaluate_variables {K : Type*} [CommRing K] [Algebra ℚ K]
    (v : ParameterIndex → K) :
    (MvPolynomial.aeval v).toRingHom ∘ polynomialVariables = v := by
  funext i
  exact MvPolynomial.aeval_X v i

private theorem evaluate_intersectionNum {K : Type*} [CommRing K] [Algebra ℚ K]
    (v : ParameterIndex → K) (g : Fin 4) :
    MvPolynomial.aeval v (intersectionNum polynomialVariables g) = intersectionNum v g := by
  change (MvPolynomial.aeval v).toRingHom (intersectionNum polynomialVariables g) = intersectionNum v g
  rw [map_intersectionNum,evaluate_variables]

private theorem evaluate_intersectionDen {K : Type*} [CommRing K] [Algebra ℚ K]
    (v : ParameterIndex → K) (g : Fin 4) :
    MvPolynomial.aeval v (intersectionDen polynomialVariables g) = intersectionDen v g := by
  change (MvPolynomial.aeval v).toRingHom (intersectionDen polynomialVariables g) = intersectionDen v g
  rw [map_intersectionDen,evaluate_variables]

private theorem evaluate_anchorNum {K : Type*} [CommRing K] [Algebra ℚ K]
    (v : ParameterIndex → K) (g i : Fin 4) :
    MvPolynomial.aeval v (anchorNum polynomialVariables g i) = anchorNum v g i := by
  change (MvPolynomial.aeval v).toRingHom (anchorNum polynomialVariables g i) = anchorNum v g i
  rw [map_anchorNum,evaluate_variables]

private theorem evaluate_anchorDen {K : Type*} [CommRing K] [Algebra ℚ K]
    (v : ParameterIndex → K) (g i : Fin 4) :
    MvPolynomial.aeval v (anchorDen polynomialVariables g i) = anchorDen v g i := by
  change (MvPolynomial.aeval v).toRingHom (anchorDen polynomialVariables g i) = anchorDen v g i
  rw [map_anchorDen,evaluate_variables]

private theorem evaluate_offLineNumerator {K : Type*} [CommRing K] [Algebra ℚ K]
    (v : ParameterIndex → K) (g i : Fin 4) :
    MvPolynomial.aeval v (offLineNumerator polynomialVariables g i) = offLineNumerator v g i := by
  change (MvPolynomial.aeval v).toRingHom (offLineNumerator polynomialVariables g i) = offLineNumerator v g i
  rw [map_offLineNumerator,evaluate_variables]

private theorem generic_nonzero {v : ParameterIndex → ℝ} (h : AlgebraicIndependent ℚ v)
    (p : MvPolynomial ParameterIndex ℚ) (hSample : MvPolynomial.aeval sample p ≠ 0) :
    MvPolynomial.aeval v p ≠ 0 := by
  intro he
  have hp : p=0 := h (by simpa only [map_zero] using he)
  exact hSample (by rw [hp,map_zero])

private theorem generic_quotient_ne {v : ParameterIndex → ℝ} (h : AlgebraicIndependent ℚ v)
    (a b c d : MvPolynomial ParameterIndex ℚ)
    (hb : MvPolynomial.aeval sample b ≠ 0) (hd : MvPolynomial.aeval sample d ≠ 0)
    (hSample : MvPolynomial.aeval sample a / MvPolynomial.aeval sample b ≠
      MvPolynomial.aeval sample c / MvPolynomial.aeval sample d) :
    MvPolynomial.aeval v a / MvPolynomial.aeval v b ≠
      MvPolynomial.aeval v c / MvPolynomial.aeval v d := by
  intro he
  have hEqual := (div_eq_div_iff (generic_nonzero h b hb) (generic_nonzero h d hd)).mp he
  apply generic_nonzero h (a*d-c*b) ?_ (by simp only [map_sub,map_mul,hEqual,sub_self])
  simp only [map_sub,map_mul]
  exact sub_ne_zero.mpr (fun he => hSample ((div_eq_div_iff hb hd).mpr he))

private theorem intersection_den_ne {v : ParameterIndex → ℝ} (h : AlgebraicIndependent ℚ v)
    (g : Fin 4) : intersectionDen v g ≠ 0 := by
  simpa only [evaluate_intersectionDen] using generic_nonzero h
    (intersectionDen polynomialVariables g) (by rw [evaluate_intersectionDen]; exact sample_intersection_den g)

private theorem anchor_den_ne {v : ParameterIndex → ℝ} (h : AlgebraicIndependent ℚ v)
    (g i : Fin 4) : anchorDen v g i ≠ 0 := by
  simpa only [evaluate_anchorDen] using generic_nonzero h
    (anchorDen polynomialVariables g i) (by rw [evaluate_anchorDen]; exact sample_anchor_den g i)

private theorem generic_intersections_injective {v : ParameterIndex → ℝ}
    (h : AlgebraicIndependent ℚ v) : Function.Injective (intersectionValue v) := by
  intro g j he
  by_contra hne
  have hDist := generic_quotient_ne h
    (intersectionNum polynomialVariables g) (intersectionDen polynomialVariables g)
    (intersectionNum polynomialVariables j) (intersectionDen polynomialVariables j)
    (by simpa only [evaluate_intersectionDen] using sample_intersection_den g)
    (by simpa only [evaluate_intersectionDen] using sample_intersection_den j)
    (by simpa only [intersectionValue,evaluate_intersectionNum,evaluate_intersectionDen]
      using sample_intersection_inj.ne hne)
  exact (show intersectionValue v g ≠ intersectionValue v j from
    by simpa only [intersectionValue,evaluate_intersectionNum,evaluate_intersectionDen]
      using hDist) he

private theorem generic_anchors_injective {v : ParameterIndex → ℝ}
    (h : AlgebraicIndependent ℚ v) :
    Function.Injective (fun p : Fin 4 × Fin 4 => anchorValue v p.1 p.2) := by
  rintro ⟨g,i⟩ ⟨m,j⟩ he
  by_contra hne
  have hTest : anchorValue sample g i ≠ anchorValue sample m j := fun hz =>
    hne (sample_anchor_inj hz)
  have hDist := generic_quotient_ne h
    (anchorNum polynomialVariables g i) (anchorDen polynomialVariables g i)
    (anchorNum polynomialVariables m j) (anchorDen polynomialVariables m j)
    (by simpa only [evaluate_anchorDen] using sample_anchor_den g i)
    (by simpa only [evaluate_anchorDen] using sample_anchor_den m j)
    (by simpa only [anchorValue,evaluate_anchorNum,evaluate_anchorDen] using hTest)
  exact (show anchorValue v g i ≠ anchorValue v m j from
    by simpa only [anchorValue,evaluate_anchorNum,evaluate_anchorDen] using hDist) he

private theorem generic_anchor_off {v : ParameterIndex → ℝ}
    (h : AlgebraicIndependent ℚ v) (g i : Fin 4) :
    (anchorValue v g i)^2 ≠ slope v*anchorValue v g i+intercept v := by
  have hPoly : offLineNumerator v g i ≠ 0 := by
    simpa only [evaluate_offLineNumerator] using generic_nonzero h
      (offLineNumerator polynomialVariables g i)
      (by simpa only [evaluate_offLineNumerator] using sample_off_line g i)
  intro he
  apply hPoly
  unfold anchorValue at he
  field_simp [anchor_den_ne h g i] at he
  unfold offLineNumerator
  linear_combination he

/-- The fourth endpoint in each block is chosen so both secants pass through
the first secant's intersection with the shared line. -/
noncomputable def construction (v : ParameterIndex → ℝ) (h : AlgebraicIndependent ℚ v) :
    FourIntersections where
  slope := slope v
  intercept := intercept v
  label := anchorValue v
  abscissa := intersectionValue v
  label_injective := generic_anchors_injective h
  abscissa_injective := generic_intersections_injective h
  anchor_off_line := generic_anchor_off h
  on_first := by
    intro g
    change slope v*intersectionValue v g+intercept v =
      (anchorValue v g (0:Fin 3).castSucc+anchorValue v g (1:Fin 3).castSucc)*
        intersectionValue v g-anchorValue v g (0:Fin 3).castSucc*anchorValue v g (1:Fin 3).castSucc
    simp only [anchorValue_castSucc,intersectionValue]
    field_simp [intersection_den_ne h g]
    unfold intersectionNum intersectionDen
    ring
  on_second := by
    intro g
    change slope v*intersectionValue v g+intercept v =
      (anchorValue v g (2:Fin 3).castSucc+anchorValue v g (Fin.last 3))*
        intersectionValue v g-anchorValue v g (2:Fin 3).castSucc*anchorValue v g (Fin.last 3)
    simp only [anchorValue_castSucc,anchorValue_last,intersectionValue]
    let u := intersectionNum v g
    let d := intersectionDen v g
    let m := slope v
    let b := intercept v
    let t := seed v g 2
    let c := ((m-t)*u+b*d)/(u-t*d)
    change m*(u/d)+b = (t+c)*(u/d)-t*c
    have hd : d≠0 := intersection_den_ne h g
    have hc : u-t*d≠0 := by
      simpa only [anchorDen,Fin.snoc_last] using anchor_den_ne h g (Fin.last 3)
    have hU := div_mul_cancel₀ u hd
    have hC : c*(u-t*d)=(m-t)*u+b*d := div_mul_cancel₀ _ hc
    apply mul_right_cancel₀ hd
    calc
      _ = m*(u/d*d)+b*d := by ring
      _ = m*u+b*d := by rw [hU]
      _ = t*u+c*(u-t*d) := by rw [hC]; ring
      _ = t*(u/d*d)+c*(u/d*d-t*d) := by rw [hU]
      _ = _ := by ring

theorem construction_free_parameters (v : ParameterIndex → ℝ)
    (h : AlgebraicIndependent ℚ v) : (construction v h).freeParameters = v := by
  funext i
  rcases i with k | ⟨g,j⟩
  · fin_cases k <;> rfl
  · exact anchorValue_castSucc v g j

#print axioms construction
#print axioms construction_free_parameters

end Erdos101ElevenAbscissae
