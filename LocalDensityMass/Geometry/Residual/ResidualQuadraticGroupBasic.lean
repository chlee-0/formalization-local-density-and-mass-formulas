import LocalDensityMass.Geometry.Residual.ResidualQuadraticTargetCoordinates

noncomputable section
open Module TensorProduct CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
    (L : BasedLattice A F n) (D : DyadicBase A κ)

attribute [local instance] Over.cartesianMonoidalCategory

/-- All target scheme group laws come from the full quadratic point functor. -/
def residualQuadraticGroup (j : ℕ) : GrpObj (Over.mk (L.residualQuadraticProjection D j)) := by
  letI := L.residualModule D j
  exact QuadraticOrthogonal.groupObject (L.residualQuadraticBasis D j) (L.residualQuadratic D j)

end LocalDensityMass.BasedLattice
