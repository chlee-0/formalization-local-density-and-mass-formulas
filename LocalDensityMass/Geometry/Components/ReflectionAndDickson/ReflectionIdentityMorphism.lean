import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionIdentityCoordinates
import LocalDensityMass.Geometry.Residual.ResidualQuadraticGroupBasic
import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticOrthogonalAffinePoints

/-! Same entire identity coordinates and the full group unit,
over arbitrary receiving algebras, including zero and nonreduced rings. -/
noncomputable section
open IsLocalRing CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (j : ℕ)
  {T : Type u} [CommRing T] [Algebra κ T]

/-- The entire named identity is the full-target counit. -/
theorem reflectionIdentityCoordinates_counit :
    letI := L.residualModule D j
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D j)) :=
      L.residualQuadraticGroup D j
    L.reflectionIdentityCoordinates D j T =
      (Algebra.ofId κ T).comp
        (AffineEtaleReduction.counit (A := κ) (L.residualQuadraticRing D j)) := by
  letI := L.residualModule D j
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D j)) :=
    L.residualQuadraticGroup D j
  apply (QuadraticOrthogonal.represented (L.residualQuadraticBasis D j)
    (L.residualQuadratic D j)).injective
  rw [L.reflectionIdentityCoordinates_eq, Equiv.apply_symm_apply]
  exact (QuadraticOrthogonal.represented_one (L.residualQuadraticBasis D j)
    (L.residualQuadratic D j)).symm

/-- The named coordinates give the full group identity morphism. -/
theorem reflectionIdentityMorphism_one :
    letI := L.residualModule D j
    letI := L.residualQuadraticGroup D j
    AffineEtaleReduction.affineMap (A := κ)
      (T := L.residualQuadraticRing D j) (U := T)
      (L.reflectionIdentityCoordinates D j T) =
        (1 : AffineEtaleReduction.affine (A := κ) T ⟶ Over.mk (L.residualQuadraticProjection D j)) := by
  letI := L.residualModule D j
  letI := L.residualQuadraticGroup D j
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D j)) :=
    L.residualQuadraticGroup D j
  apply (AffineEtaleReduction.coordinatesEquiv (L.residualQuadraticRing D j)).injective
  change AffineEtaleReduction.coordinates (L.residualQuadraticRing D j)
      (AffineEtaleReduction.affineMap (A := κ)
        (T := L.residualQuadraticRing D j) (U := T)
        (L.reflectionIdentityCoordinates D j T)) =
    AffineEtaleReduction.coordinates (L.residualQuadraticRing D j)
      (1 : AffineEtaleReduction.affine (A := κ) T ⟶ Over.mk (L.residualQuadraticProjection D j))
  rw [AffineEtaleReduction.coordinates_affineMap]
  exact (L.reflectionIdentityCoordinates_counit D j (T := T)).trans
    (AffineEtaleReduction.coordinates_one (A := κ) (T := T)
      (L.residualQuadraticRing D j)).symm

end LocalDensityMass.BasedLattice
