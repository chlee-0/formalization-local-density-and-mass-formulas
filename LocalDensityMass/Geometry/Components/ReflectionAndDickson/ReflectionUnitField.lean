import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionUnitNorm

/-! The stored unit norm supplies the field nonvanishing condition.
Both full point matrices come from the existing unit-symmetry specialization. -/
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
  {K : Type u} [Field K] [Algebra κ K]

/-- No extra nonzero-norm certificate is needed to specialize the unit point. -/
theorem reflectionUnitPoint_field (σ : T →ₐ[κ] K)
    (p : L.TensorReflectionPoint D.uniformizer i D.uniformizer_irreducible.ne_zero T) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    ∃ hw : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)
        (ScalarExtension.map σ (L.residueTensorProjection D i p.vector)) ≠ 0,
      QuadraticOrthogonal.pointMap (T := T) (U := K) (L.residualQuadraticBasis D i)
        (L.residualQuadratic D i) σ (L.reflectionUnitPoint D i p) =
      QuadraticOrthogonal.symmetryPoint (L.residualQuadraticBasis D i)
        (L.residualQuadratic D i)
        (ScalarExtension.map σ (L.residueTensorProjection D i p.vector)) hw := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  have hc := L.reflectionResidualUnitInverse D i p
  have hvalue : σ (↑(p.normUnit⁻¹) : T) *
      ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)
        (ScalarExtension.map σ (L.residueTensorProjection D i p.vector)) = 1 := by
    rw [ScalarExtension.quadratic_natural, ← map_mul, hc, map_one]
  have hw : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)
      (ScalarExtension.map σ (L.residueTensorProjection D i p.vector)) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hvalue
    exact zero_ne_one hvalue
  refine ⟨hw, ?_⟩
  exact QuadraticOrthogonal.unitSymmetryPoint_field (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) K σ (L.residueTensorProjection D i p.vector)
    (↑(p.normUnit⁻¹) : T) hc hw

end LocalDensityMass.BasedLattice
