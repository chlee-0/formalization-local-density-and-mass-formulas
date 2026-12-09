import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticTestsBasic
import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticMapBasic
import LocalDensityMass.Geometry.Residual.ResidualQuadraticPointsBasic

/-! The full quadratic factor evaluated on a scheme test. -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj TensorProduct

namespace LocalDensityMass.Manuscript.Section07

open BasedLattice

universe u

attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] originalResidualModule originalResidualTower

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) (j : ℕ)
  (hj : L.geometricDilatationStage_identityDefect D 0 ≤ j) (i : ℕ)

set_option maxRecDepth 1024 in
set_option maxHeartbeats 650000 in
/-- The represented point of the factor is its quadratic test point. -/
theorem residueQuadraticSourcePoint_eq_testPoint
    (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ Over.mk (L.componentResidueProjection D j)) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.componentResidueRingAlgebra D j
    let c := NaiveOrthogonal.affineOverHomEquiv (L.componentResidueRing D j) X p
    let f := L.residueQuadraticMap D j hj i
    L.residualQuadraticSchemePointsMulEquiv D i X (p ≫ f) =
      L.residueQuadraticTestPoint D j hj i c := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D j
  letI : Algebra (L.geometricDilatationStage D j).carrier (L.componentResidueRing D j) :=
    Algebra.TensorProduct.rightAlgebra
  let c := NaiveOrthogonal.affineOverHomEquiv (L.componentResidueRing D j) X p
  let f := L.residueQuadraticMap D j hj i
  let onCoordinates := QuadraticOrthogonal.represented (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) (T := NaiveOrthogonal.globalRing X)
  have hCoordinates := L.residueQuadraticMap_coordinates D j hj i X p
  have hTest := L.residueQuadraticCoordinates_test D j hj i c
  change onCoordinates (NaiveOrthogonal.affineOverHomEquiv (L.residualQuadraticRing D i) X (p ≫ f)) = _
  exact (congrArg onCoordinates hCoordinates).trans hTest

end LocalDensityMass.Manuscript.Section07
