import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ReducedAffineGroupAlgebraBasic
import LocalDensityMass.Foundations.FlatDescent.FiniteFieldReducedTensorBasic
import LocalDensityMass.Geometry.Residual.ResidualQuadraticGroupBasic

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance] Over.cartesianMonoidalCategory

/-- Tensor square of the same reduced target ring is reduced. -/
theorem residualReducedQuadraticRing_tensor_reduced (i : ℕ) :
    IsReduced (L.residualReducedQuadraticRing D i ⊗[κ] L.residualReducedQuadraticRing D i) := by
  letI := L.residualReducedQuadraticRing_reduced D i
  exact FiniteFieldReducedTensor.reduced κ _ _

end LocalDensityMass.BasedLattice
