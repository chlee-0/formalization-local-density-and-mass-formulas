import LocalDensityMass.Foundations.CotangentTheory.PolynomialCocycleDifferential

/-! First-row correction of a characteristic-two symmetric polynomial
cocycle. Every correction is constructed from the given polynomial. -/
noncomputable section
open MvPolynomial
namespace LocalDensityMass.PolynomialCocycleHalving
universe u v w
variable {R : Type u} [CommRing R]

/-- Literal substitution of the sole variable. -/
def line {τ : Type v} (x : MvPolynomial τ R) :
    LineRing (R := R) →ₐ[R] MvPolynomial τ R := aeval fun _ => x

theorem map_line {τ : Type v} {ν : Type w}
    (f : MvPolynomial τ R →ₐ[R] MvPolynomial ν R) (x : MvPolynomial τ R)
    (g : LineRing (R := R)) : f (line x g) = line (f x) g := by
  have he : f.comp (line x) = line (f x) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [line]
  exact AlgHom.congr_fun he g

theorem line_sub {τ : Type v} (x : MvPolynomial τ R) (p : PairRing (R := R)) :
    line x (rightZero p) = sub x 0 p := by
  change line x (sub (X 0) 0 p) = _
  rw [map_sub]
  simp [line]

theorem line_identity (g : LineRing (R := R)) : line (X 0) g = g := by
  have he : (line (X 0) : LineRing (R := R) →ₐ[R] LineRing (R := R)) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    simp [line,hi]
  exact AlgHom.congr_fun he g

theorem pderiv_line {τ : Type v} (j : τ) (x : MvPolynomial τ R)
    (g : LineRing (R := R)) :
    pderiv j (line x g) = line x (pderiv 0 g) * pderiv j x := by
  classical
  induction g using MvPolynomial.induction_on with
  | C c => simp [line]
  | add p q hp hq => simp only [map_add,hp,hq,add_mul]
  | mul_X p i hp =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [line,pderiv_mul,pderiv_X,Pi.single_apply] at *
    rw [hp]
    ring

/-- Repeated differentiation in a single variable vanishes at literal 2=0. -/
theorem pderiv_twice_zero {τ : Type v} (h2 : (2 : R) = 0)
    (j : τ) (p : MvPolynomial τ R) : pderiv j (pderiv j p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,hp,hq,add_zero]
  | mul_X p i hp =>
    by_cases hi : i = j
    · subst i
      simp [pderiv_mul,pderiv_X,Pi.single_apply,hp]
      have hz := two_zero (τ := τ) h2
      linear_combination (pderiv j p) * hz
    · simp [pderiv_mul,pderiv_X,Pi.single_apply,hi,Ne.symm hi,hp]

/-- The first row is the coefficient of the second variable. -/
def row (p : PairRing (R := R)) : LineRing (R := R) := rightZero (pderiv 1 p)

theorem row_partial (p : PairRing (R := R)) (hc : defect p = 0) :
    pderiv 1 p = line (X 0 + X 1) (row p) - line (X 1) (row p) := by
  simpa only [row,line_sub] using partial_from_row p hc

/-- Its derivative is translation-invariant,as an entire polynomial equation. -/
theorem row_derivative_translation (h2 : (2 : R) = 0) (p : PairRing (R := R))
    (hc : defect p = 0) :
    line (X 0 + X 1 : PairRing (R := R)) (pderiv 0 (row p)) =
      line (X 1) (pderiv 0 (row p)) := by
  have h := congrArg (pderiv (R := R) 1) (row_partial p hc)
  rw [pderiv_twice_zero h2] at h
  simp only [_root_.map_sub,pderiv_line,map_add,pderiv_X,Pi.single_apply] at h
  simp at h
  exact sub_eq_zero.mp h.symm

/-- The derivative is constant. No coefficient constancy is supplied. -/
theorem row_derivative_constant (h2 : (2 : R) = 0) (p : PairRing (R := R))
    (hc : defect p = 0) :
    pderiv 0 (row p) = line 0 (pderiv 0 (row p)) := by
  have h := congrArg rightZero (row_derivative_translation h2 p hc)
  simp only [rightZero,map_line] at h
  simpa [sub,line_identity] using h

/-- The t*g(t) correction. -/
def rowCorrection (p : PairRing (R := R)) : LineRing (R := R) := X 0 * row p

/-- Whole coboundary, with the chosen sign convention. -/
def coboundary (g : LineRing (R := R)) : PairRing (R := R) :=
  line (X 0 + X 1) g - line (X 0) g - line (X 1) g

/-- The constant g'(0) is retained as its constant polynomial. -/
def rowScalar (p : PairRing (R := R)) : PairRing (R := R) :=
  line 0 (pderiv 0 (row p))

def rowResidual (p : PairRing (R := R)) : PairRing (R := R) :=
  p - coboundary (rowCorrection p) - rowScalar p * X 0 * X 1

theorem line_row_derivative (h2 : (2 : R) = 0) (p : PairRing (R := R))
    (hc : defect p = 0) (x : PairRing (R := R)) :
    line x (pderiv 0 (row p)) = rowScalar p := by
  have h := congrArg (line x) (row_derivative_constant h2 p hc)
  rw [map_line] at h
  simpa [rowScalar] using h

theorem pderiv_rowScalar (p : PairRing (R := R)) (i : Fin 2) :
    pderiv i (rowScalar p) = 0 := by
  simp [rowScalar,pderiv_line]

/-- The entire correction derivative equals the partial plus a*x. -/
theorem correction_partial (h2 : (2 : R) = 0) (p : PairRing (R := R))
    (hc : defect p = 0) :
    pderiv 1 (coboundary (rowCorrection p)) = pderiv 1 p + rowScalar p * X 0 := by
  simp only [coboundary,_root_.map_sub,pderiv_line]
  simp [rowCorrection,pderiv_mul,pderiv_X,Pi.single_apply,line]
  have hg := row_partial p hc
  have hs := line_row_derivative h2 p hc (X 0 + X 1)
  have hy := line_row_derivative h2 p hc (X 1)
  simp [line] at hg hs hy
  rw [hs,hy]
  linear_combination -hg

/-- Removing the coboundary and Witt coefficient kills the whole partial. -/
theorem residual_partial (h2 : (2 : R) = 0) (p : PairRing (R := R))
    (hc : defect p = 0) : pderiv 1 (rowResidual p) = 0 := by
  simp only [rowResidual,_root_.map_sub,correction_partial h2 p hc,
    pderiv_mul,pderiv_rowScalar,pderiv_X,Pi.single_apply]
  simp only [ite_true,show (0 : Fin 2) ≠ 1 from by decide,ite_false,
    zero_mul,zero_add,mul_zero,add_zero,mul_one]
  have hz := two_zero (τ := Fin 2) h2
  linear_combination -(rowScalar p * X 0) * hz

/-- Coboundaries satisfy the three-variable cocycle equation. -/
theorem defect_coboundary (g : LineRing (R := R)) : defect (coboundary g) = 0 := by
  simp only [defect,coboundary,_root_.map_sub,map_line,map_add]
  simp [sub]
  simp only [add_assoc]
  ring

theorem swap_coboundary (g : LineRing (R := R)) : swap (coboundary g) = coboundary g := by
  simp only [swap,coboundary,_root_.map_sub,map_line,map_add]
  simp [sub]
  rw [add_comm (X 1) (X 0)]
  ring

theorem swap_rowScalar (p : PairRing (R := R)) : swap (rowScalar p) = rowScalar p := by
  simp only [swap,rowScalar,map_line,map_zero]

theorem residual_swap (p : PairRing (R := R)) (hs : swap p = p) :
    swap (rowResidual p) = rowResidual p := by
  simp only [rowResidual,swap,_root_.map_sub,map_mul]
  change swap p - swap (coboundary (rowCorrection p)) - swap (rowScalar p) *
    sub (X 1) (X 0) (X 0) * sub (X 1) (X 0) (X 1) = _
  rw [hs,swap_coboundary,swap_rowScalar]
  simp [sub]
  ring

theorem residual_partials (h2 : (2 : R) = 0) (p : PairRing (R := R))
    (hc : defect p = 0) (hs : swap p = p) : ∀ i, pderiv i (rowResidual p) = 0 := by
  have hy := residual_partial h2 p hc
  have hx := congrArg (pderiv (R := R) 0) (residual_swap p hs)
  simp only [swap,pderiv_sub,pderiv_X,Pi.single_apply] at hx
  simp [hy] at hx
  intro i
  fin_cases i
  · exact hx.symm
  · exact hy

/-- The arbitrary row is removed constructively before the UNIQUE whole halving. -/
theorem expand_contract_residual (h2 : (2 : R) = 0) (p : PairRing (R := R))
    (hc : defect p = 0) (hs : swap p = p) :
    expand 2 (PolynomialEvenDescent.contract (rowResidual p)) = rowResidual p :=
  PolynomialEvenDescent.expand_contract h2 _ (residual_partials h2 p hc hs)
/-- Literal substitution of an entire coboundary. -/
theorem sub_coboundary {τ : Type v} (x y : MvPolynomial τ R)
    (g : LineRing (R := R)) :
    sub x y (coboundary g) = line (x+y) g - line x g - line y g := by
  simp only [coboundary,_root_.map_sub,map_line,map_add]
  simp [sub]

/-- The correction itself vanishes at the unit coordinate. -/
theorem correction_at_zero (p : PairRing (R := R)) :
    line (0 : LineRing (R := R)) (rowCorrection p) = 0 := by
  simp [rowCorrection,line]

theorem residual_leftZero (p : PairRing (R := R)) (hl : leftZero p = 0) :
    leftZero (rowResidual p) = 0 := by
  simp only [leftZero,rowResidual,_root_.map_sub,map_mul,sub_coboundary,
    rowScalar,map_line,map_zero]
  change leftZero p - (line (0 + X 0) (rowCorrection p) -
    line 0 (rowCorrection p) - line (X 0) (rowCorrection p)) -
    line 0 (pderiv 0 (row p)) * sub 0 (X 0) (X 0) * sub 0 (X 0) (X 1) = 0
  rw [hl,zero_add,correction_at_zero]
  simp [sub]

theorem residual_rightZero (p : PairRing (R := R)) (hr : rightZero p = 0) :
    rightZero (rowResidual p) = 0 := by
  simp only [rightZero,rowResidual,_root_.map_sub,map_mul,sub_coboundary,
    rowScalar,map_line,map_zero]
  change rightZero p - (line (X 0 + 0) (rowCorrection p) -
    line (X 0) (rowCorrection p) - line 0 (rowCorrection p)) -
    line 0 (pderiv 0 (row p)) * sub (X 0) 0 (X 0) * sub (X 0) 0 (X 1) = 0
  rw [hr,add_zero,correction_at_zero]
  simp [sub]

/-- The correction and scalar xy preserve the entire cocycle equation. -/
theorem residual_defect (p : PairRing (R := R)) (hc : defect p = 0) :
    defect (rowResidual p) = 0 := by
  simp only [defect,rowResidual,_root_.map_sub,map_add,map_mul,
    sub_coboundary,rowScalar,map_line,map_zero]
  unfold defect at hc
  simp [sub,add_assoc] at hc ⊢
  linear_combination hc

/-- Constructed residual and its whole inverse expansion, with cocycle,
symmetry and both normalizations. No zero-row certificate is received. -/
theorem halve_after_row_removal (h2 : (2 : R) = 0) (p : PairRing (R := R))
    (hc : defect p = 0) (hs : swap p = p) (hl : leftZero p = 0)
    (hr : rightZero p = 0) :
    ∃ q : PairRing (R := R),
      p = coboundary (rowCorrection p) + rowScalar p * X 0 * X 1 + expand 2 q ∧
      defect q = 0 ∧ swap q = q ∧ leftZero q = 0 ∧ rightZero q = 0 := by
  let r := rowResidual p
  have hp : ∀ i, pderiv i r = 0 := residual_partials h2 p hc hs
  refine ⟨PolynomialEvenDescent.contract r,?_,defect_contract h2 r hp (residual_defect p hc),
    swap_contract h2 r hp (residual_swap p hs),
    leftZero_contract h2 r hp (residual_leftZero p hl),
    rightZero_contract h2 r hp (residual_rightZero p hr)⟩
  rw [PolynomialEvenDescent.expand_contract h2 r hp]
  dsimp [r,rowResidual]
  ring
end LocalDensityMass.PolynomialCocycleHalving
