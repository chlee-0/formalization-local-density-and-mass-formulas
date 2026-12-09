import LocalDensityMass.Invariants.HyperbolicReducedKernelEvaluation
import LocalDensityMass.Invariants.HyperbolicReducedKernelUnit

/-! The linear action represented by the quadratic residue factor. -/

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
set_option maxHeartbeats 900000 in
/-- The linear operator of the quadratic residue factor is the operator
used in the integral isometry comparison. -/
theorem residueQuadraticSourceAction_eq_testAction
    (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ Over.mk (L.componentResidueProjection D j)) :
    let T := NaiveOrthogonal.globalRing X
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.componentResidueRingAlgebra D j
    let c := NaiveOrthogonal.affineOverHomEquiv (L.componentResidueRing D j) X p
    let f := L.residueQuadraticMap D j hj i
    let g : (T ⊗[κ] L.Residual D i) ≃ₗ[T] (T ⊗[κ] L.Residual D i) :=
      (L.residueQuadraticTestIsometry D j hj i c).toLinearEquiv
    residueQuadraticSchemeAction D L i X (p ≫ f) = g := by
  let T := NaiveOrthogonal.globalRing X
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D j
  let c := NaiveOrthogonal.affineOverHomEquiv (L.componentResidueRing D j) X p
  let f := L.residueQuadraticMap D j hj i
  let b := L.residualQuadraticBasis D i
  let Q := L.residualQuadratic D i
  let toLinear (q : QuadraticOrthogonal.pointGroup b Q T) :=
    (QuadraticOrthogonal.pointsOrthogonalEquiv b Q T q).val
  have hPoint := residueQuadraticSourcePoint_eq_testPoint D L j hj i X p
  change toLinear (L.residualQuadraticSchemePointsMulEquiv D i X (p ≫ f)) = _
  refine (congrArg toLinear hPoint).trans ?_
  exact QuadraticOrthogonal.isometryPoint_linear b Q
    (L.residueQuadraticTestIsometry D j hj i c)

end LocalDensityMass.Manuscript.Section07
