import LocalDensityMass.Geometry.Smoothening.ProductGroupSchemesBasic
import LocalDensityMass.Geometry.Residual.ResidualQuadraticTargetCoordinates

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj MonoidalCategory
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Active factors are selected by the nonzero residual spaces. -/
def residualProductFamily (j : ↑(L.residualIndices D)) :
    Over (NaiveOrthogonal.Base (A := κ)) :=
  Over.mk (L.residualReducedQuadraticProjection D j.val)

/-- Literal categorical product over κ; this remains valid for empty support. -/
def residualProductTarget : Over (NaiveOrthogonal.Base (A := κ)) :=
  ∏ᶜ (L.residualProductFamily D)

end LocalDensityMass.BasedLattice
