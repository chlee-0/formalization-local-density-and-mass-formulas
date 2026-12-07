import LocalDensityMass.Geometry.Smoothening.IntegralLieCurveDual

/-! The integral cotangent-dual matrix obtained by differentiating a Wall curve
at the identity of the terminal smooth model. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TrivSqZeroExt
open scoped TensorProduct Matrix CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
  (v w : L.normLattice D.uniformizer i)
local notation "Sᶜ" => L.lieCurveRing D i v w
local notation "Eᶜ" => Matrix.map (L.lieCurvePolynomial D i v w) (algebraMap (Polynomial A) Sᶜ)
local notation "Jᶜ" => (!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) A)

private theorem originalCurve_inverseAtZero :
    (Eᶜ⁻¹).map (L.lieCurveEvalZero D i v w) = -Jᶜ := by
  let f : Sᶜ →ₐ[A] A := L.lieCurveEvalZero D i v w
  have hE : Eᶜ.map f.toRingHom = Jᶜ := by
    ext a b
    change L.lieCurveEvalZero D i v w
      (algebraMap (Polynomial A) Sᶜ (L.lieCurvePolynomial D i v w a b)) = _
    rw [L.lieCurveEvalZero_coefficient]
    fin_cases a <;> fin_cases b <;>
      simp [lieCurvePolynomial,lieCurveBlock,Matrix.smul_apply,smul_eq_mul]
  have hJ : (-Jᶜ)*Jᶜ = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  change (Eᶜ⁻¹).map f.toRingHom = -Jᶜ
  calc
    _ = (Eᶜ.map f.toRingHom)⁻¹ :=
      WallBlock.inverse_map f.toRingHom Eᶜ (L.lieCurvePolynomial_det_isUnit D i v w)
    _ = Jᶜ⁻¹ := by rw [hE]
    _ = -Jᶜ := Matrix.inv_eq_left_inv hJ


private theorem originalCurve_epsilonCoefficient :
    ((L.lieCurvePoint D i v w).matrix.map (L.lieCurveEvalEpsilon D i v w)).map
      TrivSqZeroExt.snd = L.lieCurveTangentMatrix D i v w := by
  let f := L.lieCurveEvalEpsilon D i v w
  let f0 := L.lieCurveEvalZero D i v w
  let P := L.lieCurveColumns D i v w
  let Q := L.lieCurveRows D i v w
  have hf (x : Sᶜ) : (f x).fst = f0 x :=
    AlgHom.congr_fun (L.lieCurveEvalEpsilon_fst D i v w) x
  let t : Sᶜ := algebraMap (Polynomial A) Sᶜ Polynomial.X
  let Ps : Matrix (Fin n) (Fin 2) Sᶜ := P.map (algebraMap A Sᶜ)
  let Qs : Matrix (Fin 2) (Fin n) Sᶜ := Q.map (algebraMap A Sᶜ)
  let K : Matrix (Fin n) (Fin n) Sᶜ := Ps * Eᶜ⁻¹ * Qs
  have ht : f t = DualNumber.eps (R := A) := by
    change L.lieCurveEvalEpsilon D i v w
      (algebraMap (Polynomial A) Sᶜ Polynomial.X) = _
    rw [L.lieCurveEvalEpsilon_coefficient,Polynomial.aeval_X]
  have heps (z : Sᶜ) : (f (t*z)).snd = f0 z := by
    rw [map_mul,ht]
    change 0 * (f z).snd + 1 * (f z).fst = f0 z
    rw [zero_mul,one_mul,zero_add,hf]
  have hP : Ps.map f0 = P := by
    ext a b
    change f0 (algebraMap A Sᶜ (P a b)) = P a b
    exact f0.commutes (P a b)
  have hQ : Qs.map f0 = Q := by
    ext a b
    change f0 (algebraMap A Sᶜ (Q a b)) = Q a b
    exact f0.commutes (Q a b)
  have hK : K.map f0 = P * (Eᶜ⁻¹).map f0 * Q := by
    change (Ps * Eᶜ⁻¹ * Qs).map f0 = _
    rw [Matrix.map_mul,Matrix.map_mul,hP,hQ]
  have hpoint : (L.lieCurvePoint D i v w).matrix = 1 - t • K := by
    rw [L.lieCurvePoint_matrix,Matrix.smul_mul,Matrix.smul_mul]
  have hraw : ((L.lieCurvePoint D i v w).matrix.map f).map TrivSqZeroExt.snd =
      -(P * (Eᶜ⁻¹).map f0 * Q) := by
    rw [hpoint,← hK]
    ext a b
    change (f ((1 : Matrix (Fin n) (Fin n) Sᶜ) a b - t * K a b)).snd = -f0 (K a b)
    have h1 : (f ((1 : Matrix (Fin n) (Fin n) Sᶜ) a b)).snd = 0 := by
      classical
      by_cases h : a = b
      · subst b
        simp
      · simp [Matrix.one_apply,h]
    rw [map_sub,TrivSqZeroExt.snd_sub,h1,heps,zero_sub]
  change ((L.lieCurvePoint D i v w).matrix.map f).map TrivSqZeroExt.snd = P * Jᶜ * Q
  rw [hraw,L.originalCurve_inverseAtZero D i v w,Matrix.mul_neg,Matrix.neg_mul,neg_neg]

variable (m : ℕ)
/-- The cotangent-dual matrix is the full integral P J Q. -/
theorem lieCurveCotangentDual_matrix :
    L.identityDualMatrix D m (L.lieCurveCotangentDual D i v w m) =
      L.lieCurveTangentMatrix D i v w := by
  have hp := L.lieCurveAlgebraMap_point D i v w m
  have he := L.originalCurve_epsilonCoefficient D i v w
  ext a b
  change L.lieCurveCotangentDual D i v w m
    (AffineEtaleReduction.IdentityDifferential.d (L.geometricDilatationStage D m).carrier
      (AffineEtaleReduction.counit (A := A) (L.geometricDilatationStage D m).carrier)
      ((L.universalPoint D m).matrix a b)) = _
  rw [L.lieCurveCotangentDual_d]
  have hc := congrArg (fun p : NaiveOrthogonal.Point L.gram Sᶜ => p.matrix a b) hp
  change L.lieCurveAlgebraMap D i v w m
    ((L.universalPoint D m).matrix a b) =
      (L.lieCurvePoint D i v w).matrix a b at hc
  change (L.lieCurveEvalEpsilon D i v w
    (L.lieCurveAlgebraMap D i v w m ((L.universalPoint D m).matrix a b))).snd = _
  rw [hc]
  exact congrArg (fun M => M a b) he

-- The Wall curves give the generators π_F^(-i) ρ(v ∧ w) of the exterior lattice
-- in the image of the cotangent-dual map. Linearity gives the inclusion on their span.
end LocalDensityMass.BasedLattice
