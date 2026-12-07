import LocalDensityMass.Foundations.OrthogonalGroups.UnitQuadraticSymmetryNaturality
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionUnitNorm
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionReceivingUnitCoefficient
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionResidualVectorBinding
import LocalDensityMass.Foundations.FlatDescent.GeometricTensorVectorRealization

/-! Whole tensor-point composition and ring-valued unit-point transport. -/
noncomputable section
open IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)

/-- Composition retains the entire vector, norm unit and norm equation. -/
theorem reflectionTensorPoint_map_comp
    {T U V : Type u} [CommRing T] [CommRing U] [CommRing V]
    [Algebra A T] [Algebra A U] [Algebra A V]
    (p : L.TensorReflectionPoint D.uniformizer i D.uniformizer_irreducible.ne_zero T)
    (φ : T →ₐ[A] U) (ψ : U →ₐ[A] V) :
    (p.map φ).map ψ = p.map (ψ.comp φ) := by
  cases p
  simp only [TensorReflectionPoint.map, ScalarExtension.map_comp]
  all_goals rfl

section Receiving
variable {T U : Type u} [CommRing T] [CommRing U]
  [Algebra A T] [Algebra κ T] [Algebra A U] [Algebra κ U]
  [towerT : letI : Algebra A κ := D.reduction.toAlgebra; IsScalarTower A κ T]
  [towerU : letI : Algebra A κ := D.reduction.toAlgebra; IsScalarTower A κ U]

/-- Same quotient vector and inverse norm transport both full unit-point arrays. -/
theorem reflectionUnitPoint_receiving_natural (σ : T →ₐ[κ] U)
    (p : L.TensorReflectionPoint D.uniformizer i D.uniformizer_irreducible.ne_zero T) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    QuadraticOrthogonal.pointMap (T := T) (U := U)
      (L.residualQuadraticBasis D i) (L.residualQuadratic D i) σ
      (L.reflectionUnitPoint D i p) =
        L.reflectionUnitPoint D i (p.map (σ.restrictScalars A)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  have hCoefficient := L.reflectionReceivingUnitCoefficient D i σ p
  unfold reflectionUnitPoint
  apply QuadraticOrthogonal.isometryPoint_natural
  intro z
  change ScalarExtension.map σ
    (z + ((↑(p.normUnit⁻¹) : T) *
      QuadraticMap.polar (ScalarExtension.quadratic (T := T) (L.residualQuadratic D i))
        z (L.residueTensorProjection D i p.vector)) • L.residueTensorProjection D i p.vector) =
    ScalarExtension.map σ z +
      ((↑((p.map (σ.restrictScalars A)).normUnit⁻¹) : U) *
        QuadraticMap.polar (ScalarExtension.quadratic (T := U) (L.residualQuadratic D i))
          (ScalarExtension.map σ z)
          (L.residueTensorProjection D i (p.map (σ.restrictScalars A)).vector)) •
        L.residueTensorProjection D i (p.map (σ.restrictScalars A)).vector
  rw [hCoefficient, map_add, ScalarExtension.map_smul, map_mul,
    ← QuadraticOrthogonal.scalar_polar_natural (L.residualQuadratic D i),
    L.residueTensorProjection_receiving_natural]
  rfl

end Receiving
end LocalDensityMass.BasedLattice
