import LocalDensityMass.Foundations.FiniteGroups.FiniteAffineGroupDimension
import LocalDensityMass.Geometry.Residual.ResidualQuadraticGeometryBasic
import LocalDensityMass.Geometry.Residual.ResidualProductBasic
import LocalDensityMass.Foundations.OrthogonalGroups.ReducedQuadraticGroup
import LocalDensityMass.Geometry.Residual.OddResidualDimension

/-! The dimension of the product of the reduced residual orthogonal groups is the
sum of their dimensions. This includes the empty product and zero-dimensional
factors. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Same categorical product/family and factor groups/geometry. Empty support and zero/omitted factors retained. -/
theorem residualProductTarget_dimension :
    topologicalKrullDim (L.residualProductTarget D).left =
      ∑ j : ↑(L.residualIndices D),
        ((L.residualDimension D j.val * (L.residualDimension D j.val-1)/2 : ℕ) : WithBot ENat) := by
  have h := FiniteAffineGroupDimension.dimension (L.residualProductFamily D)
    (fun j => L.residualReducedQuadraticGroup D j.val)
    (fun j => (L.residualReducedQuadratic_geometry D j.val).1)
    (fun j => (L.residualReducedQuadratic_geometry D j.val).2)
  change topologicalKrullDim (L.residualProductTarget D).left =
    ∑ j : ↑(L.residualIndices D), topologicalKrullDim (L.residualReducedQuadraticScheme D j.val) at h
  exact h.trans (Finset.sum_congr rfl (fun j _ => L.residualReducedQuadraticScheme_dimension D j.val))
end LocalDensityMass.BasedLattice
