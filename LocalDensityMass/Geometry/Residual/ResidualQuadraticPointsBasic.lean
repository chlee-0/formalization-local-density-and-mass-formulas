import LocalDensityMass.Geometry.Residual.ResidualQuadraticGroupBasic

/-! The residual quadratic target schemes, built from the
canonical quotients and their derived finite bases. Reduced targets/source
morphisms remain separate. -/
noncomputable section
open Module TensorProduct CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
    (L : BasedLattice A F n) (D : DyadicBase A κ)

attribute [local instance] Over.cartesianMonoidalCategory

open scoped CategoryTheory.MonObj

set_option maxRecDepth 1024 in
/-- Every scheme test has the true full quadratic residual target points. -/
def residualQuadraticSchemePointsMulEquiv (j : ℕ) (X : Over (NaiveOrthogonal.Base (A := κ))) :
    letI := L.residualModule D j
    letI := L.residualQuadraticGroup D j
    (X ⟶ Over.mk (L.residualQuadraticProjection D j)) ≃*
      QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D j) (L.residualQuadratic D j)
        (NaiveOrthogonal.globalRing X) := by
  letI := L.residualModule D j
  letI := L.residualQuadraticGroup D j
  exact QuadraticOrthogonal.schemePointsMulEquiv (L.residualQuadraticBasis D j)
    (L.residualQuadratic D j) X
end LocalDensityMass.BasedLattice
