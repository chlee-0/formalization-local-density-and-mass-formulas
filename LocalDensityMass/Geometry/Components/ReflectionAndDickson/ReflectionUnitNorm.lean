import LocalDensityMass.Foundations.OrthogonalGroups.UnitQuadraticSymmetryBasic
import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticProjectionBasic
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.NaiveReflection

/-! The full residual vector and inverse norm of a tensor
reflection point, over every receiving algebra, including nonreduced tests. -/
noncomputable section
open IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
  {T : Type u} [CommRing T] [Algebra A T] [Algebra κ T]
  [towerAT : letI : Algebra A κ := D.reduction.toAlgebra; IsScalarTower A κ T]

/-- The entire quotient quadratic value is the stored norm unit. -/
theorem reflectionResidualUnitNorm :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    ∀ p : L.TensorReflectionPoint D.uniformizer i D.uniformizer_irreducible.ne_zero T,
      (p.normUnit : T) = ScalarExtension.quadratic (T := T) (L.residualQuadratic D i)
        (L.residueTensorProjection D i p.vector) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  intro p
  have h := congrArg (fun q : QuadraticForm T _ => q p.vector)
    (L.residueTensorProjection_quadratic D (T := T) i)
  exact p.norm_eq.trans h.symm

/-- The inverse of same stored unit satisfies the full residual norm equation. -/
theorem reflectionResidualUnitInverse :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    ∀ p : L.TensorReflectionPoint D.uniformizer i D.uniformizer_irreducible.ne_zero T,
      (↑(p.normUnit⁻¹) : T) * ScalarExtension.quadratic (T := T) (L.residualQuadratic D i)
        (L.residueTensorProjection D i p.vector) = 1 := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  intro p
  rw [← L.reflectionResidualUnitNorm D i p]
  exact p.normUnit.inv_mul

/-- Both full symmetry matrices come from the tensor point without a new norm premise. -/
def reflectionUnitPoint :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    L.TensorReflectionPoint D.uniformizer i D.uniformizer_irreducible.ne_zero T →
      QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) T := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  intro p
  exact QuadraticOrthogonal.unitSymmetryPoint (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) (L.residueTensorProjection D i p.vector)
    (↑(p.normUnit⁻¹) : T) (L.reflectionResidualUnitInverse D i p)

end LocalDensityMass.BasedLattice
