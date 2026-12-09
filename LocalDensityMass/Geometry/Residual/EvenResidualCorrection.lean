import LocalDensityMass.Geometry.Smoothening.QuadraticOrthogonalSmooth
import LocalDensityMass.Foundations.OrthogonalGroups.EvenPolarNondegeneracyBasic
import LocalDensityMass.Geometry.Residual.ResidualQuadraticTargetCoordinates

/-! Same even residual full quadratic derivative and square-zero
correction over all receiving algebras and target smoothness. -/
noncomputable section
open Module
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ T : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] [CommRing T] [Algebra κ T] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Even parity and radical zero give the base polar unit. -/
theorem residualEvenPolar_det_isUnit (i : ℕ) (he : Even (L.residualDimension D i)) :
    letI := L.residualModule D i
    IsUnit (LinearMap.BilinForm.toMatrix (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i).polarBilin).det := by
  letI := L.residualModule D i
  letI := L.residual_finiteDimensional D i
  let Q := L.residualQuadratic D i
  change Even (Module.finrank κ (L.Residual D i)) at he
  have hk : LinearMap.ker Q.polarBilin = ⊥ :=
    Quadratic.polar_kernel_eq_bot_of_even Q (L.residual_quadratic_radical_eq_bot D i) he
  have hr : LinearMap.BilinForm.IsRefl Q.polarBilin :=
    fun x y h => (QuadraticMap.polar_comm Q y x).trans h
  have hn : Q.polarBilin.Nondegenerate := hr.nondegenerate_iff_separatingLeft.mpr
    (LinearMap.separatingLeft_iff_ker_eq_bot.mpr hk)
  exact isUnit_iff_ne_zero.mpr
    ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (L.residualQuadraticBasis D i)).mp hn)

/-- The same polar unit survives every algebra, including zero/nilpotent tests. -/
theorem residualEvenScalarPolar_det_isUnit (i : ℕ) (he : Even (L.residualDimension D i)) :
    letI := L.residualModule D i
    IsUnit (LinearMap.BilinForm.toMatrix ((L.residualQuadraticBasis D i).baseChange T)
      (ScalarExtension.quadratic (T := T) (L.residualQuadratic D i)).polarBilin).det := by
  letI := L.residualModule D i
  exact QuadraticOrthogonal.scalar_polar_det_isUnit (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) (L.residualEvenPolar_det_isUnit D i he)

/-- All quadratic defects have a matrix preimage over every algebra. -/
theorem residualEvenQuadraticDerivative_surjective (i : ℕ) (he : Even (L.residualDimension D i)) :
    letI := L.residualModule D i
    Function.Surjective
      (QuadraticOrthogonal.identityQuadraticDerivativeForm ((L.residualQuadraticBasis D i).baseChange T)
        (ScalarExtension.quadratic (T := T) (L.residualQuadratic D i))) := by
  letI := L.residualModule D i
  intro E
  let b := (L.residualQuadraticBasis D i).baseChange T
  let Q := ScalarExtension.quadratic (T := T) (L.residualQuadratic D i)
  exact ⟨_, QuadraticOrthogonal.quadraticDefectCorrection_spec b Q
    (L.residualEvenScalarPolar_det_isUnit D (T := T) i he) E⟩

/-- Exact same-form quadratic defect correction on every square-zero receiving test. -/
theorem residualEven_squareZero_quadraticCorrection (i : ℕ)
    (he : Even (L.residualDimension D i)) (I : Ideal T) (hI : I ^ 2 = ⊥) :
    letI := L.residualModule D i
    ∀ (E : QuadraticForm T (T ⊗[κ] L.Residual D i)) (hE : ∀ x, E x ∈ I)
      (x : T ⊗[κ] L.Residual D i),
    let b := (L.residualQuadraticBasis D i).baseChange T
    let Q := ScalarExtension.quadratic (T := T) (L.residualQuadratic D i)
    Q (Matrix.toLin b b (1 - QuadraticOrthogonal.quadraticDefectCorrection b Q E) x) = Q x - E x := by
  letI := L.residualModule D i
  intro E hE x
  exact QuadraticOrthogonal.squareZero_quadraticDefectCorrection
    ((L.residualQuadraticBasis D i).baseChange T)
    (ScalarExtension.quadratic (T := T) (L.residualQuadratic D i)) I hI
    (L.residualEvenScalarPolar_det_isUnit D (T := T) i he) E hE x
/-- Smoothness of the same full even residual coordinate ring. -/
theorem residualEvenQuadraticRing_smooth (i : ℕ) (he : Even (L.residualDimension D i)) :
    Algebra.Smooth κ (L.residualQuadraticRing D i) := by
  letI := L.residualModule D i
  exact QuadraticOrthogonal.smooth_of_polar_det_isUnit (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) (L.residualEvenPolar_det_isUnit D i he)

/-- Scheme smoothness is on the same residual projection. -/
theorem residualEvenQuadraticProjection_smooth (i : ℕ) (he : Even (L.residualDimension D i)) :
    AlgebraicGeometry.Smooth (L.residualQuadraticProjection D i) := by
  apply (AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr (L.residualEvenQuadraticRing_smooth D i he)
end LocalDensityMass.BasedLattice
