import LocalDensityMass.Geometry.Residual.ResidualQuadraticTargetCoordinates

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Topology
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Individual reduced target has its true affine finite-type structure. -/
theorem residualReducedQuadratic_geometry (i : ℕ) :
    IsAffine (L.residualReducedQuadraticScheme D i) ∧
      LocallyOfFiniteType (L.residualReducedQuadraticProjection D i) := by
  refine ⟨inferInstanceAs (IsAffine (Spec (CommRingCat.of (L.residualReducedQuadraticRing D i)))),?_⟩
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  exact RingHom.finiteType_algebraMap.mpr (L.residualReducedQuadraticRing_finiteType D i)

end LocalDensityMass.BasedLattice
